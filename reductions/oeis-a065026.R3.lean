import OMAStatements.S_oeis_a065026

-- Submitted by MistyDay86 with permission from the author (note #503114).
-- uses note #503114
-- Original Lean proof: https://github.com/wtho704/open-math-agents/commit/fda52225f371c1dd65c34bf0e7761a63c17498b2

/-! # Barker's subset-sum and subset-product recurrence

Colin Barker conjectured the recurrence and the rational series in A065026.
Bill McEachen supplied the first 42 terms. This reduction settles all of the
subset-sum conditions. Only two explicit multiplicative exclusions remain.

At the start of a pair let S be the sum of the prefix, and let u,v be the
two largest missing sums below the midpoint. The new entries are S-v and
S-v+u. The missing sums of the extended prefix are a finite set and its
reflection. The symmetric_insert lemma verifies the overlap exactly. -/

namespace OMA.R_oeis_a065026_R3

open OMA.S_oeis_a065026 Finset

theorem insert_sums {F : Finset ℕ} {b : ℕ} (hb : b ∉ F) (x : ℕ) :
    x ∈ (insert b F).subsetSum ↔ x ∈ F.subsetSum ∨ (b ≤ x ∧ x-b ∈ F.subsetSum) := by
  constructor
  · intro h
    obtain ⟨t, ht, hs⟩ := mem_subsetSum_iff.mp h
    by_cases hbt : b ∈ t
    · right
      have sub : t.erase b ⊆ F := by
        intro q hq
        exact (mem_insert.mp (ht (mem_of_mem_erase hq))).resolve_left (ne_of_mem_erase hq)
      have eq := Finset.sum_erase_add _ (fun q : ℕ => q) hbt
      refine ⟨by omega,mem_subsetSum_iff.mpr ⟨_,sub,by omega⟩⟩
    · left; refine mem_subsetSum_iff.mpr ⟨t,?_,hs⟩
      intro q hq
      rcases mem_insert.mp (ht hq) with rfl|hit
      · exact (hbt hq).elim
      · exact hit
  · rintro (h|⟨le,h⟩)
    · exact subsetSum_mono (subset_insert _ _) h
    · obtain ⟨t, ht, hs⟩ := mem_subsetSum_iff.mp h
      refine mem_subsetSum_iff.mpr ⟨insert b t,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun h => hb (ht h)),hs]; omega

theorem reachable_of_sum {F : Finset ℕ} {m : ℕ} (hm : 0 < m) (h : m ∈ F.subsetSum) :
    Reachable F m := by
  obtain ⟨t,ht,hs⟩ := mem_subsetSum_iff.mp h
  refine ⟨t,ht,?_,Or.inl hs⟩
  by_contra! empty
  simp [empty] at hs; omega

theorem no_reach {F : Finset ℕ} {b : ℕ} (hs : b ∉ F.subsetSum)
    (hp : ∀ t ⊆ F, (∏ x ∈ t,x) ≠ b) : ¬ Reachable F b := by
  rintro ⟨t,ht,_,sum|prod⟩
  · exact hs (mem_subsetSum_iff.mpr ⟨_,ht,sum⟩)
  · exact hp t ht prod

theorem product_filter {F : Finset ℕ} {b : ℕ}
    (test : ∀ t ∈ (F.filter (fun x => x ∣ b)).powerset, (∏ x ∈ t,x) ≠ b) :
    ∀ t ⊆ F, (∏ x ∈ t,x) ≠ b := by
  intro t ht he
  refine test t (mem_powerset.mpr ?_) he
  intro x hx
  exact mem_filter.mpr ⟨ht hx, he ▸ Finset.dvd_prod_of_mem (fun z : ℕ => z) hx⟩

theorem next_from_mex {n b : ℕ} (hn : 1 ≤ n) (hb : 0 < b)
    (no : ¬ Reachable (terms n).toFinset b)
    (covers : ∀ x, 0 < x → x < b → Reachable (terms n).toFinset x) :
    terms (n+1) = terms n ++ [b] ∧ a (n+1) = b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let A := {x : ℕ | 0 < x ∧ ¬ Reachable (terms (k+1)).toFinset x}
  have hit : b ∈ A := ⟨hb,no⟩
  have mem := Nat.sInf_mem (Set.nonempty_of_mem hit)
  have e : sInf A=b := le_antisymm (Nat.sInf_le hit) (by
    by_contra! smaller
    exact mem.2 (covers _ mem.1 smaller))
  have q : terms (k+1+1) = terms (k+1) ++ [b] := by
    change terms (k+1) ++ [sInf A] = _; rw [e]
  exact ⟨q,by simp [a,q]⟩

theorem sum_holes_insert {F E : Finset ℕ} {s b : ℕ} (fresh : b ∉ F)
    (old : ∀ x, x ∈ F.subsetSum ↔ x ≤ s ∧ x ∉ E)
    (rangeE : ∀ x ∈ E, x ≤ s) :
    ∀ x, x ∈ (insert b F).subsetSum ↔ x ≤ s+b ∧
      x ∉ E.filter (·<b) ∪ ((E.filter (fun z => s<b+z ∨ b+z ∈ E)).image (b+·)) ∪ Ioo s b := by
  intro x
  rw [insert_sums fresh,old,old]
  have image_iff : x ∈ (E.filter (fun z => s<b+z ∨ b+z ∈ E)).image (b+·) ↔
      b ≤ x ∧ x-b ∈ E ∧ (s<x ∨ x ∈ E) := by
    constructor
    · intro hx; obtain ⟨z,hz,e⟩ := mem_image.mp hx
      have p := mem_filter.mp hz
      change b+z=x at e
      have h : x-b=z := by omega
      exact ⟨by omega,h ▸ p.1,by simpa [e] using p.2⟩
    · rintro ⟨h,m,c⟩; have e : b+(x-b)=x := by omega
      exact mem_image.mpr ⟨x-b,mem_filter.mpr ⟨m,by simpa [e] using c⟩,e⟩
  simp only [mem_union,mem_filter,mem_Ioo,image_iff]
  by_cases hx : x ∈ E <;> by_cases hm : x-b ∈ E
  all_goals
    try have h₁ : x ≤ s := rangeE _ (by assumption)
    try have h₂ : x-b ≤ s := rangeE _ (by assumption)
    simp only [hx,hm,or_true,true_or,and_true,true_and,and_false,false_and,
      or_false,false_or,not_false_eq_true,not_true_eq_false]
    try omega
  all_goals
    rw [false_iff]; rintro ⟨_,no⟩; exact no (Or.inl (lt_or_ge x b))

theorem symmetric_insert {F H D : Finset ℕ} {s b : ℕ} (fresh : b ∉ F)
    (bs : b ≤ s) (small : ∀ h ∈ H, h<b) (dsmall : ∀ h ∈ D, h<b)
    (old : ∀ x, x ∈ F.subsetSum ↔ x ≤ s ∧ x ∉ H ∧ s-x ∉ H)
    (lower : ∀ x<b, x ∈ D ↔ x ∈ H ∨ s-x ∈ H)
    (noboth : ∀ x ∈ H, ∀ y ∈ H, x+y ≠ s-b) :
    ∀ x, x ∈ (insert b F).subsetSum ↔ x ≤ s+b ∧ x ∉ D ∧ s+b-x ∉ D := by
  intro x; rw [insert_sums fresh,old,old]
  by_cases low : x<b
  · have l := lower x low
    have nh : s+b-x ∉ D := fun hit => by have := dsmall _ hit; omega
    have le : x ≤ s := by omega
    simp only [le,nh,not_false_eq_true,and_true,true_and]
    grind only [cases Or] 
  by_cases high : s<x
  · by_cases top : x ≤ s+b
    · have q : s+b-x<b := by omega
      have l := lower (s+b-x) q
      have e : s-(s+b-x)=x-b := by omega
      have e' : s-(x-b)=s+b-x := by omega
      rw [e] at l
      have out : x ∉ D := fun hit => by have := dsmall _ hit; omega
      simp only [top,out,e',true_and,not_false_eq_true]
      grind only [cases Or]
    · have o : ¬x ≤ s := by omega
      have p : ¬x-b ≤ s := by omega
      simp [top,o,p]
  · have mid : b ≤ x := by omega
    have xu : x ≤ s := by omega
    have xa : x ∉ D := fun h => by have := dsmall _ h; omega
    have xb : s+b-x ∉ D := fun h => by have := dsmall _ h; omega
    have left : x ∉ H := fun h => by have := small _ h; omega
    have right : s-(x-b) ∉ H := fun h => by have := small _ h; omega
    have cov : s-x ∉ H ∨ x-b ∉ H := by
      by_contra! h
      exact noboth _ h.1 _ h.2 (by omega)
    have all : x ≤ s+b := by omega
    have less : x-b ≤ s := by omega
    simp only [mid,xu,xa,xb,left,right,all,less,not_false_eq_true,true_and,and_true,
      iff_true]
    exact cov

theorem finite_mex {F E : Finset ℕ} {s b : ℕ} (hb : 0 < b)
    (old : ∀ x, x ∈ F.subsetSum ↔ x ≤ s ∧ x ∉ E)
    (gap : s < b ∨ b ∈ E)
    (prod : ∀ t ∈ (F.filter (fun x => x ∣ b)).powerset, (∏ x ∈ t,x) ≠ b)
    (covered : ∀ x ∈ E.filter (·<b) ∪ Ioo s b,
      ∃ t ∈ (F.filter (fun y => y ∣ x)).powerset, t.Nonempty ∧ (∏ y ∈ t,y)=x) :
    ¬ Reachable F b ∧ ∀ x, 0<x → x<b → Reachable F x := by
  refine ⟨no_reach (fun h => ?_) (product_filter prod),?_⟩
  · obtain ⟨le,miss⟩ := (old _).mp h
    rcases gap with g|g
    · omega
    · exact miss g
  · intro x pos small
    by_cases h : x ∈ F.subsetSum
    · exact reachable_of_sum pos h
    have m : x ∈ E.filter (·<b) ∪ Ioo s b := by
      rw [old] at h
      by_cases le : x ≤ s
      · exact mem_union_left _ (mem_filter.mpr ⟨by tauto,small⟩)
      · exact mem_union_right _ (mem_Ioo.mpr ⟨by omega,small⟩)
    obtain ⟨t,ht,ne,pr⟩ := covered _ m
    exact ⟨t,fun q hq => (mem_filter.mp (mem_powerset.mp ht hq)).1,ne,Or.inr pr⟩

theorem initial_data :
    terms 16=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728] : List ℕ) ∧
    (∀ n ≤ 16, a n = ([0, 1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728] : List ℕ).getD n 0) ∧
    (∀ x, x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728] : List ℕ).toFinset.subsetSum ↔ x ≤ 15208 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 3752} : Finset ℕ) ∧ 15208-x ∉ ({8, 50, 134, 452, 536, 1256, 3752} : Finset ℕ)) := by
  have s0 (x : ℕ) : x ∈ (∅ : Finset ℕ).subsetSum ↔ x ≤ 0 ∧ x ∉ (∅ : Finset ℕ) := by
    simp [Finset.subsetSum]
  have l1 : terms 1 = [1] := rfl
  have fresh1 : 1 ∉ (∅ : Finset ℕ) := by decide
  have union1 : insert 1 (∅ : Finset ℕ) = ([1] : List ℕ).toFinset := by decide
  have gap1 : (∅ : Finset ℕ).filter (·<1) ∪ (((∅ : Finset ℕ).filter (fun z => 0<1+z ∨ 1+z ∈ (∅ : Finset ℕ))).image (1+·)) ∪ Ioo 0 1 = (∅ : Finset ℕ) := by decide
  have s1 (x : ℕ) : x ∈ ([1] : List ℕ).toFinset.subsetSum ↔ x ≤ 1 ∧ x ∉ (∅ : Finset ℕ) := by
    have r := sum_holes_insert fresh1 s0 (by decide) x
    rwa [union1,gap1] at r
  have fresh2 : 2 ∉ ([1] : List ℕ).toFinset := by decide
  have union2 : insert 2 ([1] : List ℕ).toFinset = ([1, 2] : List ℕ).toFinset := by decide
  have gap2 : (∅ : Finset ℕ).filter (·<2) ∪ (((∅ : Finset ℕ).filter (fun z => 1<2+z ∨ 2+z ∈ (∅ : Finset ℕ))).image (2+·)) ∪ Ioo 1 2 = (∅ : Finset ℕ) := by decide
  have s2 (x : ℕ) : x ∈ ([1, 2] : List ℕ).toFinset.subsetSum ↔ x ≤ 3 ∧ x ∉ (∅ : Finset ℕ) := by
    have r := sum_holes_insert fresh2 s1 (by decide) x
    rwa [union2,gap2] at r
  have mex2 := finite_mex (F:=([1] : List ℕ).toFinset) (b:=2) (by decide) s1 (by decide) (by decide) (by decide)
  have l2 : terms 2 = ([1, 2] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 1).toFinset 2 := by rw [l1]; exact mex2.1
    have a₂ : ∀ x, 0<x → x<2 → Reachable (terms 1).toFinset x := by rw [l1]; exact mex2.2
    exact (next_from_mex (by decide : 1 ≤ 1) (by decide) a₁ a₂).1.trans (by rw [l1]; rfl)
  have fresh3 : 4 ∉ ([1, 2] : List ℕ).toFinset := by decide
  have union3 : insert 4 ([1, 2] : List ℕ).toFinset = ([1, 2, 4] : List ℕ).toFinset := by decide
  have gap3 : (∅ : Finset ℕ).filter (·<4) ∪ (((∅ : Finset ℕ).filter (fun z => 3<4+z ∨ 4+z ∈ (∅ : Finset ℕ))).image (4+·)) ∪ Ioo 3 4 = (∅ : Finset ℕ) := by decide
  have s3 (x : ℕ) : x ∈ ([1, 2, 4] : List ℕ).toFinset.subsetSum ↔ x ≤ 7 ∧ x ∉ (∅ : Finset ℕ) := by
    have r := sum_holes_insert fresh3 s2 (by decide) x
    rwa [union3,gap3] at r
  have mex3 := finite_mex (F:=([1, 2] : List ℕ).toFinset) (b:=4) (by decide) s2 (by decide) (by decide) (by decide)
  have l3 : terms 3 = ([1, 2, 4] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 2).toFinset 4 := by rw [l2]; exact mex3.1
    have a₂ : ∀ x, 0<x → x<4 → Reachable (terms 2).toFinset x := by rw [l2]; exact mex3.2
    exact (next_from_mex (by decide : 1 ≤ 2) (by decide) a₁ a₂).1.trans (by rw [l2]; rfl)
  have fresh4 : 9 ∉ ([1, 2, 4] : List ℕ).toFinset := by decide
  have union4 : insert 9 ([1, 2, 4] : List ℕ).toFinset = ([1, 2, 4, 9] : List ℕ).toFinset := by decide
  have gap4 : (∅ : Finset ℕ).filter (·<9) ∪ (((∅ : Finset ℕ).filter (fun z => 7<9+z ∨ 9+z ∈ (∅ : Finset ℕ))).image (9+·)) ∪ Ioo 7 9 = ({8} : Finset ℕ) := by decide
  have s4 (x : ℕ) : x ∈ ([1, 2, 4, 9] : List ℕ).toFinset.subsetSum ↔ x ≤ 16 ∧ x ∉ ({8} : Finset ℕ) := by
    have r := sum_holes_insert fresh4 s3 (by decide) x
    rwa [union4,gap4] at r
  have mex4 := finite_mex (F:=([1, 2, 4] : List ℕ).toFinset) (b:=9) (by decide) s3 (by decide) (by decide) (by decide)
  have l4 : terms 4 = ([1, 2, 4, 9] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 3).toFinset 9 := by rw [l3]; exact mex4.1
    have a₂ : ∀ x, 0<x → x<9 → Reachable (terms 3).toFinset x := by rw [l3]; exact mex4.2
    exact (next_from_mex (by decide : 1 ≤ 3) (by decide) a₁ a₂).1.trans (by rw [l3]; rfl)
  have fresh5 : 17 ∉ ([1, 2, 4, 9] : List ℕ).toFinset := by decide
  have union5 : insert 17 ([1, 2, 4, 9] : List ℕ).toFinset = ([1, 2, 4, 9, 17] : List ℕ).toFinset := by decide
  have gap5 : ({8} : Finset ℕ).filter (·<17) ∪ ((({8} : Finset ℕ).filter (fun z => 16<17+z ∨ 17+z ∈ ({8} : Finset ℕ))).image (17+·)) ∪ Ioo 16 17 = ({8, 25} : Finset ℕ) := by decide
  have s5 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17] : List ℕ).toFinset.subsetSum ↔ x ≤ 33 ∧ x ∉ ({8, 25} : Finset ℕ) := by
    have r := sum_holes_insert fresh5 s4 (by decide) x
    rwa [union5,gap5] at r
  have mex5 := finite_mex (F:=([1, 2, 4, 9] : List ℕ).toFinset) (b:=17) (by decide) s4 (by decide) (by decide) (by decide)
  have l5 : terms 5 = ([1, 2, 4, 9, 17] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 4).toFinset 17 := by rw [l4]; exact mex5.1
    have a₂ : ∀ x, 0<x → x<17 → Reachable (terms 4).toFinset x := by rw [l4]; exact mex5.2
    exact (next_from_mex (by decide : 1 ≤ 4) (by decide) a₁ a₂).1.trans (by rw [l4]; rfl)
  have fresh6 : 25 ∉ ([1, 2, 4, 9, 17] : List ℕ).toFinset := by decide
  have union6 : insert 25 ([1, 2, 4, 9, 17] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset := by decide
  have gap6 : ({8, 25} : Finset ℕ).filter (·<25) ∪ ((({8, 25} : Finset ℕ).filter (fun z => 33<25+z ∨ 25+z ∈ ({8, 25} : Finset ℕ))).image (25+·)) ∪ Ioo 33 25 = ({8, 50} : Finset ℕ) := by decide
  have s6 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset.subsetSum ↔ x ≤ 58 ∧ x ∉ ({8, 50} : Finset ℕ) := by
    have r := sum_holes_insert fresh6 s5 (by decide) x
    rwa [union6,gap6] at r
  have mex6 := finite_mex (F:=([1, 2, 4, 9, 17] : List ℕ).toFinset) (b:=25) (by decide) s5 (by decide) (by decide) (by decide)
  have l6 : terms 6 = ([1, 2, 4, 9, 17, 25] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 5).toFinset 25 := by rw [l5]; exact mex6.1
    have a₂ : ∀ x, 0<x → x<25 → Reachable (terms 5).toFinset x := by rw [l5]; exact mex6.2
    exact (next_from_mex (by decide : 1 ≤ 5) (by decide) a₁ a₂).1.trans (by rw [l5]; rfl)
  have fresh7 : 59 ∉ ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset := by decide
  have union7 : insert 59 ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset := by decide
  have gap7 : ({8, 50} : Finset ℕ).filter (·<59) ∪ ((({8, 50} : Finset ℕ).filter (fun z => 58<59+z ∨ 59+z ∈ ({8, 50} : Finset ℕ))).image (59+·)) ∪ Ioo 58 59 = ({8, 50, 67, 109} : Finset ℕ) := by decide
  have s7 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset.subsetSum ↔ x ≤ 117 ∧ x ∉ ({8, 50, 67, 109} : Finset ℕ) := by
    have r := sum_holes_insert fresh7 s6 (by decide) x
    rwa [union7,gap7] at r
  have mex7 := finite_mex (F:=([1, 2, 4, 9, 17, 25] : List ℕ).toFinset) (b:=59) (by decide) s6 (by decide) (by decide) (by decide)
  have l7 : terms 7 = ([1, 2, 4, 9, 17, 25, 59] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 6).toFinset 59 := by rw [l6]; exact mex7.1
    have a₂ : ∀ x, 0<x → x<59 → Reachable (terms 6).toFinset x := by rw [l6]; exact mex7.2
    exact (next_from_mex (by decide : 1 ≤ 6) (by decide) a₁ a₂).1.trans (by rw [l6]; rfl)
  have fresh8 : 67 ∉ ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset := by decide
  have union8 : insert 67 ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset := by decide
  have gap8 : ({8, 50, 67, 109} : Finset ℕ).filter (·<67) ∪ ((({8, 50, 67, 109} : Finset ℕ).filter (fun z => 117<67+z ∨ 67+z ∈ ({8, 50, 67, 109} : Finset ℕ))).image (67+·)) ∪ Ioo 117 67 = ({8, 50, 134, 176} : Finset ℕ) := by decide
  have s8 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset.subsetSum ↔ x ≤ 184 ∧ x ∉ ({8, 50, 134, 176} : Finset ℕ) := by
    have r := sum_holes_insert fresh8 s7 (by decide) x
    rwa [union8,gap8] at r
  have mex8 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset) (b:=67) (by decide) s7 (by decide) (by decide) (by decide)
  have l8 : terms 8 = ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 7).toFinset 67 := by rw [l7]; exact mex8.1
    have a₂ : ∀ x, 0<x → x<67 → Reachable (terms 7).toFinset x := by rw [l7]; exact mex8.2
    exact (next_from_mex (by decide : 1 ≤ 7) (by decide) a₁ a₂).1.trans (by rw [l7]; rfl)
  have fresh9 : 176 ∉ ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset := by decide
  have union9 : insert 176 ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset := by decide
  have gap9 : ({8, 50, 134, 176} : Finset ℕ).filter (·<176) ∪ ((({8, 50, 134, 176} : Finset ℕ).filter (fun z => 184<176+z ∨ 176+z ∈ ({8, 50, 134, 176} : Finset ℕ))).image (176+·)) ∪ Ioo 184 176 = ({8, 50, 134, 226, 310, 352} : Finset ℕ) := by decide
  have s9 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset.subsetSum ↔ x ≤ 360 ∧ x ∉ ({8, 50, 134, 226, 310, 352} : Finset ℕ) := by
    have r := sum_holes_insert fresh9 s8 (by decide) x
    rwa [union9,gap9] at r
  have mex9 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset) (b:=176) (by decide) s8 (by decide) (by decide) (by decide)
  have l9 : terms 9 = ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 8).toFinset 176 := by rw [l8]; exact mex9.1
    have a₂ : ∀ x, 0<x → x<176 → Reachable (terms 8).toFinset x := by rw [l8]; exact mex9.2
    exact (next_from_mex (by decide : 1 ≤ 8) (by decide) a₁ a₂).1.trans (by rw [l8]; rfl)
  have fresh10 : 226 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset := by decide
  have union10 : insert 226 ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset := by decide
  have gap10 : ({8, 50, 134, 226, 310, 352} : Finset ℕ).filter (·<226) ∪ ((({8, 50, 134, 226, 310, 352} : Finset ℕ).filter (fun z => 360<226+z ∨ 226+z ∈ ({8, 50, 134, 226, 310, 352} : Finset ℕ))).image (226+·)) ∪ Ioo 360 226 = ({8, 50, 134, 452, 536, 578} : Finset ℕ) := by decide
  have s10 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset.subsetSum ↔ x ≤ 586 ∧ x ∉ ({8, 50, 134, 452, 536, 578} : Finset ℕ) := by
    have r := sum_holes_insert fresh10 s9 (by decide) x
    rwa [union10,gap10] at r
  have mex10 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset) (b:=226) (by decide) s9 (by decide) (by decide) (by decide)
  have l10 : terms 10 = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 9).toFinset 226 := by rw [l9]; exact mex10.1
    have a₂ : ∀ x, 0<x → x<226 → Reachable (terms 9).toFinset x := by rw [l9]; exact mex10.2
    exact (next_from_mex (by decide : 1 ≤ 9) (by decide) a₁ a₂).1.trans (by rw [l9]; rfl)
  have fresh11 : 578 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset := by decide
  have union11 : insert 578 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset := by decide
  have gap11 : ({8, 50, 134, 452, 536, 578} : Finset ℕ).filter (·<578) ∪ ((({8, 50, 134, 452, 536, 578} : Finset ℕ).filter (fun z => 586<578+z ∨ 578+z ∈ ({8, 50, 134, 452, 536, 578} : Finset ℕ))).image (578+·)) ∪ Ioo 586 578 = ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ) := by decide
  have s11 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset.subsetSum ↔ x ≤ 1164 ∧ x ∉ ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ) := by
    have r := sum_holes_insert fresh11 s10 (by decide) x
    rwa [union11,gap11] at r
  have mex11 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset) (b:=578) (by decide) s10 (by decide) (by decide) (by decide)
  have l11 : terms 11 = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 10).toFinset 578 := by rw [l10]; exact mex11.1
    have a₂ : ∀ x, 0<x → x<578 → Reachable (terms 10).toFinset x := by rw [l10]; exact mex11.2
    exact (next_from_mex (by decide : 1 ≤ 10) (by decide) a₁ a₂).1.trans (by rw [l10]; rfl)
  have fresh12 : 628 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset := by decide
  have union12 : insert 628 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset := by decide
  have gap12 : ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ).filter (·<628) ∪ ((({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ).filter (fun z => 1164<628+z ∨ 628+z ∈ ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ))).image (628+·)) ∪ Ioo 1164 628 = ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ) := by decide
  have s12 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset.subsetSum ↔ x ≤ 1792 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ) := by
    have r := sum_holes_insert fresh12 s11 (by decide) x
    rwa [union12,gap12] at r
  have mex12 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset) (b:=628) (by decide) s11 (by decide) (by decide) (by decide)
  have l12 : terms 12 = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 11).toFinset 628 := by rw [l11]; exact mex12.1
    have a₂ : ∀ x, 0<x → x<628 → Reachable (terms 11).toFinset x := by rw [l11]; exact mex12.2
    exact (next_from_mex (by decide : 1 ≤ 11) (by decide) a₁ a₂).1.trans (by rw [l11]; rfl)
  have fresh13 : 1340 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset := by decide
  have union13 : insert 1340 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset := by decide
  have gap13 : ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ).filter (·<1340) ∪ ((({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ).filter (fun z => 1792<1340+z ∨ 1340+z ∈ ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ))).image (1340+·)) ∪ Ioo 1792 1340 = ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ) := by decide
  have s13 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset.subsetSum ↔ x ≤ 3132 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ) := by
    have r := sum_holes_insert fresh13 s12 (by decide) x
    rwa [union13,gap13] at r
  have mex13 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset) (b:=1340) (by decide) s12 (by decide) (by decide) (by decide)
  have l13 : terms 13 = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 12).toFinset 1340 := by rw [l12]; exact mex13.1
    have a₂ : ∀ x, 0<x → x<1340 → Reachable (terms 12).toFinset x := by rw [l12]; exact mex13.2
    exact (next_from_mex (by decide : 1 ≤ 12) (by decide) a₁ a₂).1.trans (by rw [l12]; rfl)
  have fresh14 : 1876 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset := by decide
  have union14 : insert 1876 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset := by decide
  have gap14 : ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ).filter (·<1876) ∪ ((({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ).filter (fun z => 3132<1876+z ∨ 1876+z ∈ ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ))).image (1876+·)) ∪ Ioo 3132 1876 = ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ) := by decide
  have s14 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset.subsetSum ↔ x ≤ 5008 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ) := by
    have r := sum_holes_insert fresh14 s13 (by decide) x
    rwa [union14,gap14] at r
  have mex14 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset) (b:=1876) (by decide) s13 (by decide) (by decide) (by decide)
  have l14 : terms 14 = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 13).toFinset 1876 := by rw [l13]; exact mex14.1
    have a₂ : ∀ x, 0<x → x<1876 → Reachable (terms 13).toFinset x := by rw [l13]; exact mex14.2
    exact (next_from_mex (by decide : 1 ≤ 13) (by decide) a₁ a₂).1.trans (by rw [l13]; rfl)
  have fresh15 : 4472 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset := by decide
  have union15 : insert 4472 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset := by decide
  have gap15 : ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ).filter (·<4472) ∪ ((({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ).filter (fun z => 5008<4472+z ∨ 4472+z ∈ ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ))).image (4472+·)) ∪ Ioo 5008 4472 = ({8, 50, 134, 452, 536, 1256, 3752, 5728, 8224, 8944, 9028, 9346, 9430, 9472} : Finset ℕ) := by decide
  have s15 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset.subsetSum ↔ x ≤ 9480 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 3752, 5728, 8224, 8944, 9028, 9346, 9430, 9472} : Finset ℕ) := by
    have r := sum_holes_insert fresh15 s14 (by decide) x
    rwa [union15,gap15] at r
  have mex15 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset) (b:=4472) (by decide) s14 (by decide) (by decide) (by decide)
  have l15 : terms 15 = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 14).toFinset 4472 := by rw [l14]; exact mex15.1
    have a₂ : ∀ x, 0<x → x<4472 → Reachable (terms 14).toFinset x := by rw [l14]; exact mex15.2
    exact (next_from_mex (by decide : 1 ≤ 14) (by decide) a₁ a₂).1.trans (by rw [l14]; rfl)
  have fresh16 : 5728 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset := by decide
  have union16 : insert 5728 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728] : List ℕ).toFinset := by decide
  have gap16 : ({8, 50, 134, 452, 536, 1256, 3752, 5728, 8224, 8944, 9028, 9346, 9430, 9472} : Finset ℕ).filter (·<5728) ∪ ((({8, 50, 134, 452, 536, 1256, 3752, 5728, 8224, 8944, 9028, 9346, 9430, 9472} : Finset ℕ).filter (fun z => 9480<5728+z ∨ 5728+z ∈ ({8, 50, 134, 452, 536, 1256, 3752, 5728, 8224, 8944, 9028, 9346, 9430, 9472} : Finset ℕ))).image (5728+·)) ∪ Ioo 9480 5728 = ({8, 50, 134, 452, 536, 1256, 3752, 11456, 13952, 14672, 14756, 15074, 15158, 15200} : Finset ℕ) := by decide
  have s16 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728] : List ℕ).toFinset.subsetSum ↔ x ≤ 15208 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 3752, 11456, 13952, 14672, 14756, 15074, 15158, 15200} : Finset ℕ) := by
    have r := sum_holes_insert fresh16 s15 (by decide) x
    rwa [union16,gap16] at r
  have mex16 := finite_mex (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset) (b:=5728) (by decide) s15 (by decide) (by decide) (by decide)
  have l16 : terms 16 = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728] : List ℕ) := by
    have a₁ : ¬ Reachable (terms 15).toFinset 5728 := by rw [l15]; exact mex16.1
    have a₂ : ∀ x, 0<x → x<5728 → Reachable (terms 15).toFinset x := by rw [l15]; exact mex16.2
    exact (next_from_mex (by decide : 1 ≤ 15) (by decide) a₁ a₂).1.trans (by rw [l15]; rfl)
  refine ⟨l16,?_,?_⟩
  · intro n hn; interval_cases n <;> simp only [a, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] <;> rfl
  · intro x
    rw [s16]
    simp only [mem_insert,mem_singleton]
    omega

theorem grow_reachable {F G : Finset ℕ} (sub : F ⊆ G) {m : ℕ} (h : Reachable F m) :
    Reachable G m := by
  obtain ⟨t,ht,hne,hr⟩ := h
  exact ⟨t,ht.trans sub,hne,hr⟩

theorem first_covered {F H D : Finset ℕ} {s b : ℕ}
    (bs : b ≤ s) (old : ∀ x, x ∈ F.subsetSum ↔ x ≤ s ∧ x ∉ H ∧ s-x ∉ H)
    (lower : ∀ x<b, x ∈ D ↔ x ∈ H ∨ s-x ∈ H)
    (covered : ∀ x ∈ D, Reachable F x) :
    ∀ x, 0<x → x<b → Reachable F x := by
  intro x pos gap
  by_cases h : x ∈ D
  · exact covered x h
  · have no : ¬(x ∈ H ∨ s-x ∈ H) := fun hit => h ((lower x gap).mpr hit)
    exact reachable_of_sum pos ((old _).mpr ⟨by omega,fun z => no (.inl z),fun z => no (.inr z)⟩)

/-- Adding the two next predicted entries preserves the two reflected sets of missing sums. -/
theorem pair_geometry {F H : Finset ℕ} {s u v : ℕ}
    (hu : u ∈ H) (hv : v ∈ H) (vpos : 0<v) (separate : 2*v<u) (total : 3*u<s)
    (bounds : ∀ h ∈ H, 0<h ∧ h ≤ u ∧ (h=u ∨ h=v ∨ 2*h<v))
    (old : ∀ t, t ∈ F.subsetSum ↔ t ≤ s ∧ t ∉ H ∧ s-t ∉ H)
    (cover : ∀ h ∈ H, Reachable F h)
    (pcover : Reachable F (s-u)) :
    let x := s-v
    let y := x+u
    let D := insert (s-u) H
    (x ∉ F.subsetSum ∧ ∀ z, 0<z → z<x → Reachable F z) ∧
    (y ∉ (insert x F).subsetSum ∧ ∀ z, 0<z → z<y → Reachable (insert x F) z) ∧
    (∀ t, t ∈ (insert y (insert x F)).subsetSum ↔ t ≤ s+x+y ∧ t ∉ D ∧ s+x+y-t ∉ D) ∧
    (∀ h ∈ D, 0<h ∧ h ≤ s-u ∧ (h=s-u ∨ h=u ∨ 2*h<u)) ∧
    (∀ h ∈ D, Reachable (insert y (insert x F)) h) := by
  dsimp only
  let x := s-v
  let y := x+u
  let p := s-u
  let D := insert p H
  change (x ∉ F.subsetSum ∧ _) ∧ (y ∉ (insert x F).subsetSum ∧ _) ∧
    (∀ t, t ∈ (insert y (insert x F)).subsetSum ↔ t ≤ s+x+y ∧ t ∉ D ∧ s+x+y-t ∉ D) ∧ _ ∧ _
  have xdef : x+v=s := by dsimp [x]; omega
  have pdef : p+u=s := by dsimp [p]; omega
  have ydef : y=x+u := rfl
  have pbig : 2*u<p := by omega
  have lo (t : ℕ) (ht : t<x) : t ∈ D ↔ t ∈ H ∨ s-t ∈ H := by
    change t ∈ insert p H ↔ _
    rw [mem_insert]; constructor
    · rintro (rfl|h)
      · exact Or.inr (by rwa [show s-p=u by omega])
      · exact Or.inl h
    · rintro (h|h)
      · exact Or.inr h
      · have b := bounds _ h
        left; omega
  have nsum (j) (hj : j ∈ H) (k) (hk : k ∈ H) : j+k ≠ s-x := by
    have a := bounds _ hj; have b := bounds _ hk; omega
  have miss : x ∉ F.subsetSum := by
    intro z; have a := (old _).mp z; exact a.2.2 (by rwa [show s-x=v by omega])
  have fresh : x ∉ F := fun z => miss (subset_subsetSum z)
  have dbound (h) (hh : h ∈ D) : 0<h ∧ h ≤ p ∧ (h=p ∨ h=u ∨ 2*h<u) := by
    rcases mem_insert.mp hh with rfl|g
    · omega
    · have q := bounds _ g; omega
  have dcover (h) (hh : h ∈ D) : Reachable F h := by
    rcases mem_insert.mp hh with rfl|g
    · exact pcover
    · exact cover _ g
  have mid := symmetric_insert fresh (by omega : x ≤ s)
    (fun h (hh : h ∈ H) => by have q := bounds _ hh; omega)
    (fun h (hh : h ∈ D) => by have q := dbound _ hh; omega) old lo nsum
  have lod (t : ℕ) (ht : t<y) : t ∈ D ↔ t ∈ D ∨ s+x-t ∈ D := by
    have no : s+x-t ∉ D := fun z => by have q := dbound _ z; omega
    simp [no]
  have ns (j) (hj : j ∈ D) (k) (hk : k ∈ D) : j+k ≠ s+x-y := by
    have a := dbound _ hj; have b := dbound _ hk; omega
  have missy : y ∉ (insert x F).subsetSum := by
    intro z; have a := (mid _).mp z
    have eq : s+x-y=p := by omega
    exact a.2.2 (eq ▸ mem_insert_self _ _)
  have fy : y ∉ insert x F := fun z => missy (subset_subsetSum z)
  have hsmall (h) (hh : h ∈ D) : h<y := by have q := dbound _ hh; omega
  refine ⟨⟨miss,first_covered (by omega) old lo dcover⟩,
    ⟨missy,first_covered (by omega) mid lod (fun h hh =>
      grow_reachable (subset_insert _ _) (dcover _ hh))⟩,
    symmetric_insert fy (by omega) hsmall hsmall mid lod ns, dbound,?_⟩
  intro h hh
  exact grow_reachable ((subset_insert _ _).trans (subset_insert _ _)) (dcover _ hh)

theorem double_product {F : Finset ℕ} {q : ℕ} (two : 2 ∈ F) (hq : q ∈ F) (big : 2<q) :
    Reachable F (2*q) := by
  refine ⟨{2,q},?_,by simp,Or.inr ?_⟩
  · intro p hp; simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  · rw [prod_insert (by simp; omega),prod_singleton]

theorem checked_products {F H : Finset ℕ}
    (cert : ∀ h ∈ H, ∃ t ∈ (F.filter (fun j => j ∣ h)).powerset,
      t.Nonempty ∧ (∏ x ∈ t,x)=h) : ∀ h ∈ H, Reachable F h := by
  intro h hh
  obtain ⟨t,ht,ne,e⟩ := cert h hh
  exact ⟨t,fun q hq => (mem_filter.mp (mem_powerset.mp ht hq)).1,ne,Or.inr e⟩

theorem envelope (s u v : ℕ → ℕ) (F : ℕ → Finset ℕ)
    (s0 : s 0=15208) (u0 : u 0=3752) (v0 : v 0=1256)
    (F0 : F 0=([1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset)
    (ds : ∀ k, s (k+1)=s k+(s k-v k)+(s k-v k+u k))
    (du : ∀ k, u (k+1)=s k-u k) (dv : ∀ k, v (k+1)=u k)
    (df : ∀ k, F (k+1)=insert (s k-v k+u k) (insert (s k-v k) (F k))) :
    ∀ k, (0<v k ∧ 2*v k<u k ∧ 3*u k<s k) ∧
      ((s k-v k) ∉ (F k).subsetSum ∧ ∀ z, 0<z → z<s k-v k → Reachable (F k) z) ∧
      ((s k-v k+u k) ∉ (insert (s k-v k) (F k)).subsetSum ∧
        ∀ z, 0<z → z<s k-v k+u k → Reachable (insert (s k-v k) (F k)) z) := by
  let inv (k : ℕ) : Prop := 0<v k ∧ 2*v k<u k ∧ 3*u k<s k ∧
    2 ∈ F k ∧ (∃ q ∈ F k, 2<q ∧ s k-u k=2*q) ∧ ∃ H : Finset ℕ,
      u k ∈ H ∧ v k ∈ H ∧
      (∀ h ∈ H, 0<h ∧ h ≤ u k ∧ (h=u k ∨ h=v k ∨ 2*h<v k)) ∧
      (∀ z, z ∈ (F k).subsetSum ↔ z ≤ s k ∧ z ∉ H ∧ s k-z ∉ H) ∧
      (∀ h ∈ H, Reachable (F k) h)
  have start : inv 0 := by
    dsimp only [inv]; rw [s0,u0,v0,F0]
    refine ⟨by decide,by decide,by decide,by decide,⟨5728,by decide,by decide,by decide⟩,
      {8,50,134,452,536,1256,3752},by decide,by decide,by decide,initial_data.2.2,checked_products (by decide)⟩
  have step (k : ℕ) (h : inv k) : inv (k+1) ∧
      ((s k-v k) ∉ (F k).subsetSum ∧ ∀ z, 0<z → z<s k-v k → Reachable (F k) z) ∧
      ((s k-v k+u k) ∉ (insert (s k-v k) (F k)).subsetSum ∧
        ∀ z, 0<z → z<s k-v k+u k → Reachable (insert (s k-v k) (F k)) z) := by
    obtain ⟨vp,sep,tot,two,⟨q,qmem,qbig,eq⟩,H,hu,hv,profile,sums,covered⟩ := h
    have prod : Reachable (F k) (s k-u k) := eq ▸ double_product two qmem qbig
    have geom := pair_geometry hu hv vp sep tot profile sums covered prod
    refine ⟨?_,geom.1,geom.2.1⟩
    dsimp only [inv]; rw [ds,du,dv,df]
    refine ⟨by omega,by omega,by omega,
      mem_insert_of_mem (mem_insert_of_mem two),⟨_,mem_insert_self _ _,by omega,by omega⟩,
      insert (s k-u k) H,mem_insert_self _ _,mem_insert_of_mem hu,geom.2.2.2.1,geom.2.2.1,geom.2.2.2.2⟩
  have all (k : ℕ) : inv k := by
    induction k with
    | zero => exact start
    | succ k ih => exact (step k ih).1
  intro k; have h := all k
  exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,(step k h).2⟩

theorem reconstruct (s u v : ℕ → ℕ) (F : ℕ → Finset ℕ)
    (F0 : F 0=(terms 16).toFinset)
    (df : ∀ k, F (k+1)=insert (s k-v k+u k) (insert (s k-v k) (F k)))
    (geo : ∀ k, (0<v k ∧ 2*v k<u k ∧ 3*u k<s k) ∧
      ((s k-v k) ∉ (F k).subsetSum ∧ ∀ z, 0<z → z<s k-v k → Reachable (F k) z) ∧
      ((s k-v k+u k) ∉ (insert (s k-v k) (F k)).subsetSum ∧
        ∀ z, 0<z → z<s k-v k+u k → Reachable (insert (s k-v k) (F k)) z))
    (odd : ∀ k, ∀ t ⊆ F k, (∏ i ∈ t,i) ≠ s k-v k)
    (even : ∀ k, ∀ t ⊆ insert (s k-v k) (F k), (∏ i ∈ t,i) ≠ s k-v k+u k) :
    ∀ k, (terms (16+2*k)).toFinset=F k ∧ a (17+2*k)=s k-v k ∧ a (18+2*k)=s k-v k+u k := by
  have stage (k : ℕ) (prev : (terms (16+2*k)).toFinset=F k) :
      (terms (16+2*(k+1))).toFinset=F (k+1) ∧ a (17+2*k)=s k-v k ∧ a (18+2*k)=s k-v k+u k := by
    obtain ⟨bound,⟨xs,xc⟩,ys,yc⟩ := geo k
    have x := next_from_mex (n:=16+2*k) (b:=s k-v k) (by omega) (by omega)
      (by rw [prev]; exact no_reach xs (odd k)) (by rw [prev]; exact xc)
    have ex : 16+2*k+1=17+2*k := by omega
    rw [ex] at x
    have ff : (terms (17+2*k)).toFinset=insert (s k-v k) (F k) := by
      simp [x.1,List.toFinset_append,prev]
    have y := next_from_mex (n:=17+2*k) (b:=s k-v k+u k) (by omega) (by omega)
      (by rw [ff]; exact no_reach ys (even k)) (by rw [ff]; exact yc)
    have ey : 17+2*k+1=18+2*k := by omega
    rw [ey] at y
    refine ⟨?_,x.2,y.2⟩
    rw [show 16+2*(k+1)=18+2*k by omega, y.1,df]
    simp [List.toFinset_append,ff,Finset.insert_comm]
  have all (k : ℕ) : (terms (16+2*k)).toFinset=F k := by
    induction k with
    | zero => simpa using F0.symm
    | succ k ih => exact (stage k ih).1
  intro k; exact ⟨all k,(stage k (all k)).2⟩

theorem two_recurrences (s u v : ℕ → ℕ)
    (ds : ∀ k, s (k+1)=s k+(s k-v k)+(s k-v k+u k))
    (du : ∀ k, u (k+1)=s k-u k) (dv : ∀ k, v (k+1)=u k)
    (bounds : ∀ k, 0<v k ∧ 2*v k<u k ∧ 3*u k<s k) (k : ℕ) :
    let x := fun j => s j-v j
    let y := fun j => x j+u j
    x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧
    y (k+3)+2*y k=2*y (k+2)+4*y (k+1) := by
  dsimp only
  have s1 := ds k; have u1 := du k; have v1 := dv k
  have s2 := ds (k+1); have u2 := du (k+1); have v2 := dv (k+1)
  have s3 := ds (k+2); have u3 := du (k+2); have v3 := dv (k+2)
  have b0 := bounds k; have b1 := bounds (k+1); have b2 := bounds (k+2); have b3 := bounds (k+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  constructor <;> omega

theorem table_and_law (s u v : ℕ → ℕ)
    (s0 : s 0=15208) (u0 : u 0=3752) (v0 : v 0=1256)
    (ds : ∀ k, s (k+1)=s k+(s k-v k)+(s k-v k+u k))
    (du : ∀ k, u (k+1)=s k-u k) (dv : ∀ k, v (k+1)=u k)
    (bounds : ∀ k, 0<v k ∧ 2*v k<u k ∧ 3*u k<s k)
    (vals : ∀ k, a (17+2*k)=s k-v k ∧ a (18+2*k)=s k-v k+u k) :
    (∀ n ≤ 22, a n=([0,1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728,13952,17704,43112,54568,133088,168496] : List ℕ).getD n 0) ∧
    ∀ n : ℕ, 17<n → (a n : ℤ)=2*(a (n-2):ℤ)+4*(a (n-4):ℤ)-2*(a (n-6):ℤ) := by
  have small (n) (hn : n ≤ 22) : a n = ([0,1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728,13952,17704,43112,54568,133088,168496] : List ℕ).getD n 0 := by
    by_cases early : n ≤ 16
    · rw [initial_data.2.1 n early]; interval_cases n <;> rfl
    have e0 := vals 0; have e1 := vals 1; have e2 := vals 2
    have s1 := ds 0; have u1 := du 0; have v1 := dv 0
    have s2 := ds 1; have u2 := du 1; have v2 := dv 1
    norm_num at e0 e1 e2 s1 u1 v1 s2 u2 v2
    interval_cases n <;> norm_num [List.getD] <;> omega
  refine ⟨small,?_⟩
  intro n hn
  by_cases h : n ≤ 22
  · interval_cases n <;> norm_num <;> rw [small _ (by decide),small _ (by decide),small _ (by decide),small _ (by decide)] <;> decide
  obtain ⟨k,odd|even⟩ : ∃ k, n=23+2*k ∨ n=24+2*k := ⟨(n-23)/2,by omega⟩
  all_goals
    have r := two_recurrences s u v ds du dv bounds k
    dsimp only at r
    have v0' := vals k; have v1' := vals (k+1); have v2' := vals (k+2); have v3' := vals (k+3)
  · rw [show n=17+2*(k+3) by omega,show 17+2*(k+3)-2=17+2*(k+2) by omega,
      show 17+2*(k+3)-4=17+2*(k+1) by omega,show 17+2*(k+3)-6=17+2*k by omega,
      v3'.1,v2'.1,v1'.1,v0'.1]
    omega
  · rw [show n=18+2*(k+3) by omega,show 18+2*(k+3)-2=18+2*(k+2) by omega,
      show 18+2*(k+3)-4=18+2*(k+1) by omega,show 18+2*(k+3)-6=18+2*k by omega,
      v3'.2,v2'.2,v1'.2,v0'.2]
    omega

set_option maxHeartbeats 1700000 in
theorem series_of_law (f : ℕ → ℤ)
    (small : ∀ n ≤ 17, f n=([0,1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728,13952,17704,43112,54568,133088,168496] : List ℤ).getD n 0)
    (rec : ∀ n : ℕ, 17<n → f n=2*f (n-2)+4*f (n-4)-2*f (n-6)) :
    let X : PowerSeries ℤ := PowerSeries.X
    (1-2*X^2-4*X^4+2*X^6)*PowerSeries.mk f = X*(1-X)*(1+3*X+5*X^2+10*X^3+15*X^4+14*X^5+25*X^6+10*X^7+8*X^8+18*X^9+42*X^10-402*X^12-552*X^13-720*X^14-804*X^15) := by
  let X : PowerSeries ℤ := PowerSeries.X
  let G := PowerSeries.mk f
  change (1-2*X^2-4*X^4+2*X^6)*G=_
  calc
    _ = G-PowerSeries.C (2:ℤ)*(G*X^2)-PowerSeries.C (4:ℤ)*(G*X^4)+PowerSeries.C (2:ℤ)*(G*X^6) := by
      simp only [map_ofNat]; ring
    _ = PowerSeries.C (1:ℤ)*X^1+PowerSeries.C (2:ℤ)*X^2+PowerSeries.C (2:ℤ)*X^3+PowerSeries.C (5:ℤ)*X^4+PowerSeries.C (5:ℤ)*X^5-PowerSeries.C (1:ℤ)*X^6+PowerSeries.C (11:ℤ)*X^7-PowerSeries.C (15:ℤ)*X^8-PowerSeries.C (2:ℤ)*X^9+PowerSeries.C (10:ℤ)*X^10+PowerSeries.C (24:ℤ)*X^11-PowerSeries.C (42:ℤ)*X^12-PowerSeries.C (402:ℤ)*X^13-PowerSeries.C (150:ℤ)*X^14-PowerSeries.C (168:ℤ)*X^15-PowerSeries.C (84:ℤ)*X^16+PowerSeries.C (804:ℤ)*X^17 := by
      ext n
      simp only [X,G,map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_X_pow,PowerSeries.coeff_C,PowerSeries.coeff_mk]
      by_cases hn : n ≤ 17
      · interval_cases n <;> norm_num [small, List.getD]
      · have big : 17<n := by omega
        have d2 : 2 ≤ n := by omega
        have d4 : 4 ≤ n := by omega
        have d6 : 6 ≤ n := by omega
        simp only [d2,d4,d6,if_true]
        have hLe1 : 1 ≤ n := by omega
        have hNe1 : ¬n-1=0 := by omega
        have hLe2 : 2 ≤ n := by omega
        have hNe2 : ¬n-2=0 := by omega
        have hLe3 : 3 ≤ n := by omega
        have hNe3 : ¬n-3=0 := by omega
        have hLe4 : 4 ≤ n := by omega
        have hNe4 : ¬n-4=0 := by omega
        have hLe5 : 5 ≤ n := by omega
        have hNe5 : ¬n-5=0 := by omega
        have hLe6 : 6 ≤ n := by omega
        have hNe6 : ¬n-6=0 := by omega
        have hLe7 : 7 ≤ n := by omega
        have hNe7 : ¬n-7=0 := by omega
        have hLe8 : 8 ≤ n := by omega
        have hNe8 : ¬n-8=0 := by omega
        have hLe9 : 9 ≤ n := by omega
        have hNe9 : ¬n-9=0 := by omega
        have hLe10 : 10 ≤ n := by omega
        have hNe10 : ¬n-10=0 := by omega
        have hLe11 : 11 ≤ n := by omega
        have hNe11 : ¬n-11=0 := by omega
        have hLe12 : 12 ≤ n := by omega
        have hNe12 : ¬n-12=0 := by omega
        have hLe13 : 13 ≤ n := by omega
        have hNe13 : ¬n-13=0 := by omega
        have hLe14 : 14 ≤ n := by omega
        have hNe14 : ¬n-14=0 := by omega
        have hLe15 : 15 ≤ n := by omega
        have hNe15 : ¬n-15=0 := by omega
        have hLe16 : 16 ≤ n := by omega
        have hNe16 : ¬n-16=0 := by omega
        have hLe17 : 17 ≤ n := by omega
        have hNe17 : ¬n-17=0 := by omega
        simp only [hLe1,hNe1,hLe2,hNe2,hLe3,hNe3,hLe4,hNe4,hLe5,hNe5,hLe6,hNe6,hLe7,hNe7,hLe8,hNe8,hLe9,hNe9,hLe10,hNe10,hLe11,hNe11,hLe12,hNe12,hLe13,hNe13,hLe14,hNe14,hLe15,hNe15,hLe16,hNe16,hLe17,hNe17,if_true,if_false]
        rw [rec n big]; ring
    _ = _ := by simp only [map_ofNat,map_one]; ring

/-- The first entry of a pair is never a product of earlier entries. The three
integer coordinates carry the total sum and the two greatest lower holes. -/
def H1 : Prop :=
  let w := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × Finset ℕ)
    (15208,3752,1256,([1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset)
    (fun _ z =>
      let x := z.1-z.2.2.1
      let y := x+z.2.1
      (z.1+x+y,z.1-z.2.1,z.2.1,insert y (insert x z.2.2.2)))
  ∀ k : ℕ, ∀ t ⊆ (w k).2.2.2, (∏ i ∈ t,i) ≠ (w k).1-(w k).2.2.1

/-- The second entry of a pair is never a product of earlier entries,
including the first member of its pair. -/
def H2 : Prop :=
  let w := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × Finset ℕ)
    (15208,3752,1256,([1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset)
    (fun _ z =>
      let x := z.1-z.2.2.1
      let y := x+z.2.1
      (z.1+x+y,z.1-z.2.1,z.2.1,insert y (insert x z.2.2.2)))
  ∀ k : ℕ, let x := (w k).1-(w k).2.2.1
    ∀ t ⊆ insert x (w k).2.2.2, (∏ i ∈ t,i) ≠ x+(w k).2.1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065026.main := by
  intro odd even
  let w := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × Finset ℕ)
    (15208,3752,1256,([1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728] : List ℕ).toFinset)
    (fun _ z =>
      let x := z.1-z.2.2.1
      let y := x+z.2.1
      (z.1+x+y,z.1-z.2.1,z.2.1,insert y (insert x z.2.2.2)))
  let s (k : ℕ) := (w k).1
  let u (k : ℕ) := (w k).2.1
  let v (k : ℕ) := (w k).2.2.1
  let F (k : ℕ) := (w k).2.2.2
  have ds (k : ℕ) : s (k+1)=s k+(s k-v k)+(s k-v k+u k) := rfl
  have du (k : ℕ) : u (k+1)=s k-u k := rfl
  have dv (k : ℕ) : v (k+1)=u k := rfl
  have df (k : ℕ) : F (k+1)=insert (s k-v k+u k) (insert (s k-v k) (F k)) := rfl
  have geo := envelope s u v F rfl rfl rfl rfl ds du dv df
  have matched := reconstruct s u v F (by rw [initial_data.1]; rfl) df geo odd even
  have law := table_and_law s u v rfl rfl rfl ds du dv (fun k => (geo k).1) (fun k => (matched k).2)
  refine ⟨law.2,?_⟩
  have feq : (fun n : ℕ => if n=0 then (0:ℤ) else (a n:ℤ))=(fun n : ℕ => (a n:ℤ)) := by
    funext n; by_cases hn : n=0
    · subst n; rfl
    · simp [hn]
  rw [feq]
  apply series_of_law (fun n => (a n:ℤ)) _ law.2
  intro n hn
  rw [law.1 n (by omega)]; interval_cases n <;> decide

end OMA.R_oeis_a065026_R3

