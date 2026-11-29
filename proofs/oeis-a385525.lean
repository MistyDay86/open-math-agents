import OMAStatements.S_oeis_a385525

/-! The witnesses have three or four edges. Counting the available directions
rules out shorter walks with five or more edges. -/

namespace OMA.A385525

open OMA.S_oeis_a385525
open scoped BigOperators

private def magnitudes {d : ℕ} (v : Fin d → ℤ) : List ℕ :=
  (List.ofFn fun j => (v j).natAbs).insertionSort (· ≤ ·)

private theorem magnitudes_perm {d : ℕ} (v : Fin d → ℤ) :
    (magnitudes v).Perm (List.ofFn fun j => (v j).natAbs) :=
  List.perm_insertionSort _ _

private theorem magnitudes_sorted {d : ℕ} (v : Fin d → ℤ) :
    (magnitudes v).SortedLE :=
  List.sortedLE_insertionSort

private theorem congruent_iff {d : ℕ} (u v : Fin d → ℤ) :
    OMA.S_oeis_a385525.Congruent u v ↔ magnitudes u = magnitudes v := by
  constructor
  · rintro ⟨s, hs⟩
    have h : (List.ofFn fun j => (u j).natAbs).Perm (List.ofFn fun j => (v j).natAbs) := by
      have he : (fun j => (u j).natAbs) = (fun j => (v j).natAbs) ∘ s := funext hs
      rw [he]
      exact s.ofFn_comp_perm _
    exact ((magnitudes_perm u).trans (h.trans (magnitudes_perm v).symm)).eq_of_sortedLE
      (magnitudes_sorted u) (magnitudes_sorted v)
  · intro h
    let f : Fin d → ℕ := fun j => (u j).natAbs
    let g : Fin d → ℕ := fun j => (v j).natAbs
    have sorted (t : Fin d → ℤ) :
        magnitudes t = List.ofFn ((fun j => (t j).natAbs) ∘ Tuple.sort (fun j => (t j).natAbs)) :=
      ((magnitudes_perm t).trans
        ((Tuple.sort (fun j => (t j).natAbs)).ofFn_comp_perm _).symm).eq_of_sortedLE
        (magnitudes_sorted t) (Tuple.monotone_sort _).sortedLE_ofFn
    have he : f ∘ Tuple.sort f = g ∘ Tuple.sort g := List.ofFn_injective <| by
      simpa only [sorted] using h
    refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), fun j => ?_⟩
    have hj := congrFun he ((Tuple.sort f).symm j)
    simpa [f, g, Function.comp_def] using hj

private theorem two_not_walk {d s : ℕ} (h : HasWalk d 2 s) : False := by
  obtain ⟨_, _, edges, _, hclosed, hdistinct⟩ := h
  apply hdistinct (0 : Fin 2) 1 (by decide)
  refine ⟨Equiv.refl _, fun j => ?_⟩
  have hz : edges 0 j + edges 1 j = 0 := by simpa [Fin.sum_univ_two] using hclosed j
  have he : edges 0 j = -edges 1 j := by omega
  simp [he]

private theorem one_not_walk {d s : ℕ} (hd : 0 < d) (h : HasWalk d 1 s) : False := by
  obtain ⟨_, _, edges, hedge, hclosed, _⟩ := h
  let j : Fin d := ⟨0, hd⟩
  exact (hedge 0).1 j (by simpa using hclosed j)

private theorem dimension_le_square {d m s : ℕ} (h : HasWalk d m s) : d ≤ s ^ 2 := by
  obtain ⟨hm, _, edges, hedge, _, _⟩ := h
  let i : Fin m := ⟨0, hm⟩
  have hsum : (∑ _ : Fin d, (1 : ℤ)) ≤ ∑ j : Fin d, edges i j ^ 2 :=
    Finset.sum_le_sum fun j _ => by
      have hj := (hedge i).1 j
      have hh : edges i j ≤ -1 ∨ 1 ≤ edges i j := by omega
      rcases hh with h | h <;> nlinarith
  rw [(hedge i).2.2] at hsum
  exact_mod_cast (show (d : ℤ) ≤ (s : ℤ) ^ 2 by simpa using hsum)

private def template : Fin 4 → Fin 10 → ℤ :=
  ![![1, 3, 3, 3, 3, 3, 3, -1, -1, -1],
    ![1, 1, -5, -1, -1, -1, -1, 3, 3, 3],
    ![5, -5, 1, -1, -1, -1, -1, -1, -1, -1],
    ![-7, 1, 1, -1, -1, -1, -1, -1, -1, -1]]

private def paired (k : ℤ) : Fin 4 → ℤ := ![k, k, -k, -k]

private theorem all_append {m n : ℕ} {G : Type*} (u : Fin m → G) (v : Fin n → G)
    (P : G → Prop) (hu : ∀ j, P (u j)) (hv : ∀ j, P (v j)) :
    ∀ j, P (Fin.append u v j) := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa using hu k
  · simpa using hv k

private def padded (a b c : ℕ) (i : Fin 4) : Fin (10+a+b+c) → ℤ :=
  Fin.append (Fin.append (Fin.append (template i) (fun _ : Fin a => paired 2 i))
    (fun _ : Fin b => paired 3 i)) (fun _ : Fin c => paired 1 i)

private theorem padded_walk (a b c s : ℕ) (hc : 0 < c) (hs : 0 < s)
    (he : s ^ 2 = 10+a+b+c + 48+3*a+8*b) :
    HasWalk (10+a+b+c) 4 s := by
  have hn : ∀ i j, template i j ≠ 0 := by decide +kernel
  have hn' : ∀ i : Fin 4, paired 1 i ≠ 0 ∧ paired 2 i ≠ 0 ∧ paired 3 i ≠ 0 := by decide +kernel
  have habs : ∀ i : Fin 4, (paired 1 i).natAbs = 1 ∧ (paired 2 i).natAbs = 2 ∧
      (paired 3 i).natAbs = 3 := by decide +kernel
  have hsquares : ∀ i : Fin 4, (∑ j : Fin 10, template i j ^ 2) = 58 ∧
      paired 1 i ^ 2 = 1 ∧ paired 2 i ^ 2 = 4 ∧ paired 3 i ^ 2 = 9 := by decide +kernel
  have htzero : ∀ j : Fin 10, (∑ i : Fin 4, template i j) = 0 := by decide +kernel
  have hz : (∑ i : Fin 4, paired 1 i) = 0 ∧ (∑ i : Fin 4, paired 2 i) = 0 ∧
      (∑ i : Fin 4, paired 3 i) = 0 := by decide +kernel
  refine ⟨by decide, hs, padded a b c, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hn' i
      refine all_append _ _ (· ≠ 0) ?_ (fun _ => h1.1)
      refine all_append _ _ (· ≠ 0) ?_ (fun _ => h1.2.2)
      exact all_append _ _ (· ≠ 0) (hn i) (fun _ => h1.2.1)
    · let j : Fin c := ⟨0, hc⟩
      have hj := Finset.gcd_dvd (f := fun j => (padded a b c i j).natAbs)
        (Finset.mem_univ (Fin.natAdd (10+a+b) j))
      simpa [padded, (habs i).1] using hj
    · have hi := hsquares i
      simp only [padded, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
      exact_mod_cast (show 58 + a * 4 + b * 9 + c * 1 = s ^ 2 by omega)
  · have h1 : ∀ j : Fin (10+a), (∑ i : Fin 4,
         Fin.append (template i) (fun _ : Fin a => paired 2 i) j) = 0 := by
      intro j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa using htzero k
      · simpa using hz.2.1
    have h2 : ∀ j : Fin (10+a+b), (∑ i : Fin 4,
         Fin.append (Fin.append (template i) (fun _ : Fin a => paired 2 i))
           (fun _ : Fin b => paired 3 i) j) = 0 := by
      intro j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa using h1 k
      · simpa using hz.2.2
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa [padded] using h2 k
    · simpa [padded] using hz.1
  · intro i j hij
    rintro ⟨p, hp⟩
    have hsum : (∑ k, (padded a b c i k).natAbs) = ∑ k, (padded a b c j k).natAbs := by
      simp_rw [hp]
      exact Equiv.sum_comp p (fun k => (padded a b c j k).natAbs)
    have ht : ∀ i j : Fin 4, i ≠ j →
        (∑ k, (template i k).natAbs) ≠ ∑ k, (template j k).natAbs := by decide +kernel
    apply ht i j hij
    simp only [padded, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, (habs i).1, (habs i).2.1, (habs i).2.2,
      (habs j).1, (habs j).2.1, (habs j).2.2] at hsum
    omega

private def longSide (d : ℕ) : ℕ := Nat.sqrt (d+61) + 1

private theorem long_walk {d : ℕ} (hd : 66 ≤ d) : HasWalk d 4 (longSide d) := by
  let r := Nat.sqrt (d+61)
  let s := longSide d
  have hr : r ^ 2 ≤ d+61 := by simpa [r, pow_two] using Nat.sqrt_le (d+61)
  have hs : d+61 < s ^ 2 := by simpa [s, longSide, r, pow_two] using Nat.lt_succ_sqrt (d+61)
  have hrd : r ≤ d := by
    by_contra! hh
    have hpow := Nat.pow_le_pow_left (show d+1 ≤ r by omega) 2
    nlinarith
  have hs' : s ^ 2 = r ^ 2 + 2*r + 1 := by dsimp [s, longSide, r]; ring
  let q := s ^ 2 - d - 48
  let b := (2*q) % 3
  let a := (q - 8*b) / 3
  have hq : 14 ≤ q ∧ q ≤ 2*d+14 := by dsimp [q]; omega
  have hsum : 3*a + 8*b = q := by dsimp [a, b]; omega
  let c := d - (10+a+b)
  have hdc : 10+a+b+c = d := by dsimp [c]; omega
  have hw := padded_walk a b c s (by dsimp [c]; omega) (by simp [s, longSide])
    (by omega)
  simpa only [hdc] using hw

private theorem long_bound {d s : ℕ} (hd : 197 ≤ d) (hs : d ≤ s ^ 2) :
    4 * longSide d ≤ 5 * s := by
  have hs15 : 15 ≤ s := by
    by_contra! hh
    have hpow := Nat.pow_le_pow_left (show s ≤ 14 by omega) 2
    norm_num at hpow
    omega
  have ht : d + 61 < (s+2)^2 := by nlinarith
  have hsqrt : Nat.sqrt (d+61) < s+2 := (Nat.sqrt_lt).2 (by simpa [pow_two] using ht)
  dsimp [longSide]
  omega


private def row {d m : ℕ} (cells : List (List ℤ)) (i : Fin m) (j : Fin d) : ℤ :=
  (cells[j.val]?.getD [1, 1, -1, -1])[i.val]?.getD 0

private def Verified (d m s : ℕ) (cells : List (List ℤ)) : Prop :=
  0 < m ∧ 0 < s ∧
  (∀ i : Fin m, (∀ j : Fin d, row cells i j ≠ 0) ∧
    Finset.univ.gcd (fun j : Fin d => (row cells i j).natAbs) = 1 ∧
    (∑ j : Fin d, row cells i j ^ 2) = (s : ℤ) ^ 2) ∧
  (∀ j : Fin d, (∑ i : Fin m, row cells i j) = 0) ∧
  ∀ i j : Fin m, i ≠ j →
    magnitudes (row (d := d) cells i) ≠ magnitudes (row (d := d) cells j)

private instance (d m s : ℕ) (cells : List (List ℤ)) : Decidable (Verified d m s cells) := by
  unfold Verified
  infer_instance

private theorem witness (d m s : ℕ) (cells : List (List ℤ))
    (h : Verified d m s cells) : HasWalk d m s := by
  obtain ⟨hm, hs, he, hc, hi⟩ := h
  exact ⟨hm, hs, row cells, he, hc, fun i j hij h => hi i j hij ((congruent_iff _ _).mp h)⟩

private def repeatColumns (blocks : List (ℕ × List ℤ)) : List (List ℤ) :=
  blocks.flatMap fun (n, col) => List.replicate n col

private def shortPerimeters : Array ℕ := #[0, 0, 0, 84, 52, 32, 18, 24, 24, 24, 24, 24, 18, 24, 24, 24, 24, 24, 24, 24, 24, 30, 24, 30, 30, 24, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 36, 30, 36, 36, 30, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 40, 36, 36, 40, 36, 40, 42]

private def upper (d : ℕ) : ℕ :=
  shortPerimeters[d]?.getD (4 * longSide d)

private theorem upper_large {d : ℕ} (h : 66 ≤ d) : upper d = 4 * longSide d := by
  have hsize : shortPerimeters.size ≤ d := h
  rw [upper, Array.getElem?_eq_none hsize]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem small_walk (d : ℕ) (hd : 3 ≤ d) (hd' : d < 66) :
    ∃ m s, (m = 3 ∨ m = 4) ∧ HasWalk d m s ∧ m*s = upper d := by
  interval_cases d
  · exact ⟨4, 21, Or.inr rfl,
      witness 3 4 21 (repeatColumns
        [(1, [20, 4, -13, -11]), (1, [5, 19, -16, -8]), (1, [-4, -8, -4, 16])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨4, 13, Or.inr rfl,
      witness 4 4 13 (repeatColumns
        [(1, [-1, -2, 11, -8]), (1, [10, -10, -4, 4]), (1, [8, -4, 4, -8]), (1, [2, 7, -4, -5])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨4, 8, Or.inr rfl,
      witness 5 4 8 (repeatColumns
        [(1, [-1, 7, -3, -3]), (1, [6, -1, 1, -6]), (1, [5, -1, -5, 1]), (1, [1, -3, 5, -3]),
         (1, [1, -2, -2, 3])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 6, Or.inl rfl,
      witness 6 3 6 (repeatColumns
        [(1, [-4, 5, -1]), (1, [4, -1, -3]), (2, [-1, -2, 3]), (2, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 7 3 8 (repeatColumns
        [(1, [7, -1, -6]), (1, [-2, 5, -3]), (1, [-1, 4, -3]), (1, [-2, 4, -2]),
         (1, [2, -1, -1]), (1, [-1, 2, -1]), (1, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 8 3 8 (repeatColumns
        [(1, [7, -4, -3]), (1, [-1, 6, -5]), (1, [-3, -1, 4]), (2, [-1, 2, -1]),
         (3, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 9 3 8 (repeatColumns
        [(1, [-3, 6, -3]), (1, [5, -1, -4]), (1, [4, -2, -2]), (1, [-1, -3, 4]),
         (1, [3, -1, -2]), (1, [-1, -2, 3]), (2, [-1, 2, -1]), (1, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 10 3 8 (repeatColumns
        [(1, [7, -4, -3]), (1, [-1, 5, -4]), (1, [-1, 4, -3]), (1, [-2, -1, 3]),
         (1, [2, -1, -1]), (5, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 11 3 8 (repeatColumns
        [(1, [6, -4, -2]), (1, [-1, -4, 5]), (1, [4, -3, -1]), (1, [-1, 4, -3]),
         (1, [2, -1, -1]), (6, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 6, Or.inl rfl,
      witness 12 3 6 (repeatColumns
        [(1, [5, -4, -1]), (3, [-1, 2, -1]), (8, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 13 3 8 (repeatColumns
        [(1, [7, -4, -3]), (1, [-1, 4, -3]), (1, [-2, 4, -2]), (1, [-1, -2, 3]),
         (1, [-1, 2, -1]), (8, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 14 3 8 (repeatColumns
        [(1, [6, -2, -4]), (1, [-4, 6, -2]), (1, [-1, -2, 3]), (3, [-1, 2, -1]),
         (8, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 15 3 8 (repeatColumns
        [(1, [6, -3, -3]), (1, [-1, 4, -3]), (1, [-2, 4, -2]), (1, [3, -1, -2]),
         (1, [-1, 3, -2]), (1, [2, -1, -1]), (1, [-1, 2, -1]), (8, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 16 3 8 (repeatColumns
        [(1, [7, -4, -3]), (1, [-1, 4, -3]), (1, [-1, -2, 3]), (5, [-1, 2, -1]),
         (8, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 17 3 8 (repeatColumns
        [(1, [-4, 6, -2]), (1, [5, -2, -3]), (1, [3, -1, -2]), (3, [-1, 2, -1]),
         (11, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 18 3 8 (repeatColumns
        [(1, [6, -3, -3]), (1, [-1, 4, -3]), (1, [3, -1, -2]), (1, [-1, 3, -2]),
         (1, [2, -1, -1]), (5, [-1, 2, -1]), (8, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 19 3 8 (repeatColumns
        [(1, [4, -2, -2]), (2, [4, -3, -1]), (1, [-1, -3, 4]), (6, [-1, 2, -1]),
         (9, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 20 3 8 (repeatColumns
        [(1, [6, -5, -1]), (1, [-1, 3, -2]), (1, [-1, -2, 3]), (3, [2, -1, -1]),
         (3, [-1, 2, -1]), (11, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 21 3 10 (repeatColumns
        [(1, [8, -6, -2]), (1, [-3, 6, -3]), (1, [-3, -1, 4]), (1, [-1, -2, 3]),
         (2, [-1, 2, -1]), (15, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 22 3 8 (repeatColumns
        [(1, [5, -3, -2]), (1, [4, -3, -1]), (1, [-1, 3, -2]), (1, [2, -1, -1]),
         (6, [-1, 2, -1]), (12, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 23 3 10 (repeatColumns
        [(1, [8, -5, -3]), (1, [-2, 6, -4]), (1, [-3, 4, -1]), (1, [2, -1, -1]),
         (1, [-1, 2, -1]), (18, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 24 3 10 (repeatColumns
        [(2, [6, -4, -2]), (2, [-1, 4, -3]), (2, [-1, 3, -2]), (2, [2, -1, -1]),
         (16, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 8, Or.inl rfl,
      witness 25 3 8 (repeatColumns
        [(1, [-2, 4, -2]), (3, [3, -1, -2]), (4, [2, -1, -1]), (8, [-1, 2, -1]),
         (9, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 26 3 10 (repeatColumns
        [(1, [8, -7, -1]), (1, [-1, 4, -3]), (1, [3, -1, -2]), (1, [-1, 3, -2]),
         (1, [2, -1, -1]), (1, [-1, 2, -1]), (20, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 27 3 10 (repeatColumns
        [(1, [6, -3, -3]), (1, [6, -4, -2]), (1, [-2, 5, -3]), (1, [-1, 3, -2]),
         (6, [-1, 2, -1]), (17, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 28 3 10 (repeatColumns
        [(1, [7, -6, -1]), (1, [5, -4, -1]), (2, [-1, 3, -2]), (2, [-1, 2, -1]),
         (22, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 29 3 10 (repeatColumns
        [(1, [8, -6, -2]), (1, [-1, 4, -3]), (1, [3, -1, -2]), (7, [-1, 2, -1]),
         (19, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 30 3 10 (repeatColumns
        [(1, [6, -3, -3]), (1, [6, -5, -1]), (1, [-1, 3, -2]), (1, [-1, -2, 3]),
         (9, [-1, 2, -1]), (17, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 31 3 10 (repeatColumns
        [(1, [8, -6, -2]), (2, [-1, 3, -2]), (2, [2, -1, -1]), (6, [-1, 2, -1]),
         (20, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 32 3 10 (repeatColumns
        [(1, [6, -4, -2]), (1, [4, -1, -3]), (1, [4, -3, -1]), (1, [-2, 4, -2]),
         (10, [-1, 2, -1]), (18, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 33 3 10 (repeatColumns
        [(1, [6, -3, -3]), (1, [4, -1, -3]), (1, [-2, 4, -2]), (1, [3, -1, -2]),
         (1, [-1, 3, -2]), (2, [2, -1, -1]), (12, [-1, 2, -1]), (14, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 34 3 10 (repeatColumns
        [(1, [7, -3, -4]), (1, [4, -3, -1]), (1, [-1, 3, -2]), (1, [2, -1, -1]),
         (14, [-1, 2, -1]), (16, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 35 3 10 (repeatColumns
        [(1, [6, -4, -2]), (1, [4, -1, -3]), (1, [4, -3, -1]), (14, [-1, 2, -1]),
         (18, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 36 3 10 (repeatColumns
        [(1, [6, -3, -3]), (1, [-1, 4, -3]), (1, [3, -1, -2]), (1, [-1, 3, -2]),
         (7, [2, -1, -1]), (11, [-1, 2, -1]), (14, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 37 3 10 (repeatColumns
        [(1, [4, -2, -2]), (3, [4, -3, -1]), (1, [2, -1, -1]), (12, [-1, 2, -1]),
         (20, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 38 3 10 (repeatColumns
        [(1, [5, -2, -3]), (1, [4, -3, -1]), (1, [-3, 4, -1]), (5, [2, -1, -1]),
         (12, [-1, 2, -1]), (18, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 39 3 12 (repeatColumns
        [(1, [10, -8, -2]), (2, [-2, 4, -2]), (4, [-1, 2, -1]), (32, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 40 3 10 (repeatColumns
        [(3, [4, -3, -1]), (5, [2, -1, -1]), (12, [-1, 2, -1]), (20, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 41 3 12 (repeatColumns
        [(1, [9, -6, -3]), (1, [-3, 6, -3]), (1, [4, -2, -2]), (10, [-1, 2, -1]),
         (28, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 42 3 12 (repeatColumns
        [(1, [10, -8, -2]), (1, [-2, 4, -2]), (8, [-1, 2, -1]), (32, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 10, Or.inl rfl,
      witness 43 3 10 (repeatColumns
        [(1, [-2, 4, -2]), (3, [3, -1, -2]), (10, [2, -1, -1]), (14, [-1, 2, -1]),
         (15, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 44 3 12 (repeatColumns
        [(1, [-6, 7, -1]), (1, [6, -3, -3]), (1, [4, -1, -3]), (1, [4, -3, -1]),
         (12, [-1, 2, -1]), (28, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 45 3 12 (repeatColumns
        [(1, [10, -8, -2]), (12, [-1, 2, -1]), (32, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 46 3 12 (repeatColumns
        [(1, [8, -7, -1]), (1, [6, -3, -3]), (14, [-1, 2, -1]), (30, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 47 3 12 (repeatColumns
        [(2, [6, -3, -3]), (1, [5, -4, -1]), (1, [-2, 4, -2]), (17, [-1, 2, -1]),
         (26, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 48 3 12 (repeatColumns
        [(2, [7, -5, -2]), (16, [-1, 2, -1]), (30, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 49 3 12 (repeatColumns
        [(1, [9, -6, -3]), (1, [4, -2, -2]), (19, [-1, 2, -1]), (28, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 50 3 12 (repeatColumns
        [(2, [6, -3, -3]), (1, [5, -4, -1]), (21, [-1, 2, -1]), (26, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 51 3 12 (repeatColumns
        [(1, [8, -4, -4]), (1, [5, -4, -1]), (2, [2, -1, -1]), (21, [-1, 2, -1]),
         (26, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 52 3 12 (repeatColumns
        [(1, [9, -6, -3]), (4, [2, -1, -1]), (19, [-1, 2, -1]), (28, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 53 3 12 (repeatColumns
        [(2, [6, -3, -3]), (1, [-2, 4, -2]), (6, [2, -1, -1]), (20, [-1, 2, -1]),
         (24, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 54 3 12 (repeatColumns
        [(2, [6, -4, -2]), (1, [3, -1, -2]), (4, [2, -1, -1]), (20, [-1, 2, -1]),
         (27, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 55 3 12 (repeatColumns
        [(1, [6, -3, -3]), (1, [5, -4, -1]), (1, [4, -2, -2]), (5, [2, -1, -1]),
         (21, [-1, 2, -1]), (26, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 56 3 12 (repeatColumns
        [(1, [6, -3, -3]), (1, [4, -1, -3]), (1, [-3, 4, -1]), (1, [-1, 3, -2]),
         (10, [2, -1, -1]), (19, [-1, 2, -1]), (23, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 57 3 12 (repeatColumns
        [(1, [7, -5, -2]), (1, [4, -2, -2]), (8, [2, -1, -1]), (20, [-1, 2, -1]),
         (27, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 58 3 12 (repeatColumns
        [(1, [6, -3, -3]), (1, [5, -4, -1]), (9, [2, -1, -1]), (21, [-1, 2, -1]),
         (26, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨4, 10, Or.inr rfl,
      witness 59 4 10 (repeatColumns
        [(1, [6, -1, -2, -3]), (1, [-1, -1, 5, -3]), (2, [-1, 4, -1, -2]),
         (1, [-1, 3, -1, -1]), (1, [-1, -1, 3, -1]), (2, [-1, -1, -1, 3]), (1, [2, -1, 1, -2]),
         (1, [2, -1, -2, 1]), (1, [-1, 2, -2, 1])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 60 3 12 (repeatColumns
        [(1, [7, -5, -2]), (12, [2, -1, -1]), (20, [-1, 2, -1]), (27, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 61 3 12 (repeatColumns
        [(1, [6, -3, -3]), (1, [-2, 4, -2]), (15, [2, -1, -1]), (20, [-1, 2, -1]),
         (24, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨4, 10, Or.inr rfl,
      witness 62 4 10 (repeatColumns
        [(1, [6, -1, -2, -3]), (1, [-1, -1, 5, -3]), (2, [-1, 4, -1, -2]),
         (1, [-1, 3, -1, -1]), (1, [-1, -1, 3, -1]), (2, [-1, -1, -1, 3]), (1, [2, -1, -2, 1])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 12, Or.inl rfl,
      witness 63 3 12 (repeatColumns
        [(1, [5, -4, -1]), (1, [4, -2, -2]), (14, [2, -1, -1]), (21, [-1, 2, -1]),
         (26, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨4, 10, Or.inr rfl,
      witness 64 4 10 (repeatColumns
        [(1, [-1, 5, -2, -2]), (2, [4, -1, -1, -2]), (1, [-1, -1, -2, 4]),
         (3, [-1, -1, 3, -1]), (2, [2, -1, 1, -2]), (2, [-1, 2, 1, -2]), (2, [-1, 2, -2, 1])]
      ) (by decide +kernel), rfl⟩
  · exact ⟨3, 14, Or.inl rfl,
      witness 65 3 14 (repeatColumns
        [(1, [10, -6, -4]), (1, [5, -2, -3]), (1, [-3, 4, -1]), (26, [-1, 2, -1]),
         (36, [-1, -1, 2])]
      ) (by decide +kernel), rfl⟩

private theorem upper_walk (d : ℕ) (hd : 3 ≤ d) :
    ∃ m s, (m = 3 ∨ m = 4) ∧ HasWalk d m s ∧ m*s = upper d := by
  by_cases h : d < 66
  · exact small_walk d hd h
  · exact ⟨4, longSide d, Or.inr rfl, long_walk (by omega), (upper_large (by omega)).symm⟩

/-- Enumerate increasing magnitude lists of the specified length and square sum.
The first entry cannot exceed the square root of the average square. -/
private def profileSearch : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, total => if total = 0 then [[]] else []
  | k+1, lo, total =>
      ((List.range (Nat.sqrt (total / (k+1)) + 1)).filter (lo ≤ ·)).flatMap fun a =>
        (profileSearch k a (total - a^2)).map (a :: ·)

private theorem sum_sq_lower (l : List ℕ) (a : ℕ)
    (h : ∀ x ∈ l, a ≤ x) : a ^ 2 * l.length ≤ (l.map (· ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : a ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (h x (by simp)) 2
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa [Nat.mul_succ, Nat.add_comm] using Nat.add_le_add hx hl

private theorem profile_complete (l : List ℕ) (lo : ℕ)
    (hsort : l.Pairwise (· ≤ ·)) (hlo : ∀ x ∈ l, lo ≤ x) :
    l ∈ profileSearch l.length lo (l.map (· ^ 2)).sum := by
  induction l generalizing lo with
  | nil => simp [profileSearch]
  | cons x l ih =>
    have h := List.pairwise_cons.mp hsort
    have htotal : x ^ 2 * (l.length + 1) ≤ x ^ 2 + (l.map (· ^ 2)).sum := by
      rw [Nat.mul_succ]
      simpa [Nat.add_comm] using Nat.add_le_add_right (sum_sq_lower l x h.1) (x^2)
    have hroot : x ≤ Nat.sqrt ((x ^ 2 + (l.map (· ^ 2)).sum) / (l.length+1)) :=
      Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr htotal)
    simp only [List.length_cons, List.map_cons, List.sum_cons, profileSearch,
      List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨x, ⟨by omega, hlo x (by simp)⟩, ?_⟩
    simpa using ih x h.2 h.1

private def profiles (d s : ℕ) : List (List ℕ) :=
  (profileSearch d 1 (s ^ 2)).filter fun xs => xs.any (fun x => x % 2 == 1)

private theorem magnitudes_mem {d s : ℕ} (v : Fin d → ℤ)
    (hne : ∀ j, v j ≠ 0) (hg : Finset.univ.gcd (fun j => (v j).natAbs) = 1)
    (hsq : (∑ j, v j ^ 2) = (s : ℤ) ^ 2) : magnitudes v ∈ profiles d s := by
  have hperm := magnitudes_perm v
  have hl : (magnitudes v).length = d := by simpa using hperm.length_eq
  have hp : ∀ x ∈ magnitudes v, 1 ≤ x := by
    intro x hx
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hx)
    rw [← hj]
    exact Nat.one_le_iff_ne_zero.mpr (by simpa using hne j)
  have hsum : ((magnitudes v).map (· ^ 2)).sum = s ^ 2 := by
    rw [(hperm.map (· ^ 2)).sum_eq, List.map_ofFn, List.sum_ofFn]
    exact_mod_cast (show (∑ j, ((v j).natAbs : ℤ)^2) = (s : ℤ)^2 by
      simpa only [Int.natAbs_pow_two] using hsq)
  have hpos : (magnitudes v).Pairwise (· ≤ ·) := (magnitudes_sorted v).pairwise
  have hmem := profile_complete (magnitudes v) 1 hpos hp
  rw [hl, hsum] at hmem
  refine List.mem_filter.mpr ⟨hmem, List.any_eq_true.mpr ?_⟩
  by_contra! hh
  have htwo : 2 ∣ Finset.univ.gcd (fun j => (v j).natAbs) :=
    Finset.dvd_gcd fun j _ => by
      have hj : (v j).natAbs ∈ magnitudes v :=
        hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
      have hn : (v j).natAbs % 2 ≠ 1 := by simpa using hh _ hj
      omega
  simp [hg] at htwo

private theorem count_bound {d m s : ℕ} (h : HasWalk d m s) :
    m ≤ (profiles d s).length := by
  classical
  obtain ⟨_, _, e, he, _, hd⟩ := h
  let f (i : Fin m) : {xs // xs ∈ (profiles d s).toFinset} :=
    ⟨magnitudes (e i), List.mem_toFinset.mpr (magnitudes_mem _ (he i).1 (he i).2.1 (he i).2.2)⟩
  have hi : Function.Injective f := by
    intro i j h
    by_contra hne
    exact hd i j hne ((congruent_iff _ _).mpr (congrArg Subtype.val h))
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  exact hc.trans (List.toFinset_card_le _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem finite_bound :
    ∀ (d : Fin 197) (s : Fin 17), 5 * s.val < upper d.val →
      (profiles d.val s.val).length < 5 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem finite_upper : ∀ d : Fin 197, upper d.val ≤ 85 := by decide +kernel

private theorem large_walk_lower {d m s : ℕ} (h : HasWalk d m s) (hm : 5 ≤ m) :
    upper d ≤ m*s := by
  have hmul := Nat.mul_le_mul_right s hm
  by_contra! hshort
  have hstrict : 5*s < upper d := lt_of_le_of_lt hmul hshort
  by_cases hd : d < 197
  · let di : Fin 197 := ⟨d, hd⟩
    have hs : s < 17 := by have := finite_upper di; change upper d ≤ 85 at this; omega
    have hl := finite_bound di ⟨s, hs⟩ hstrict
    exact (not_lt_of_ge ((show 5 ≤ m from hm).trans (count_bound h))) hl
  · rw [upper_large (by omega)] at hstrict
    exact (not_lt_of_ge (long_bound (by omega) (dimension_le_square h))) hstrict

private theorem complete :
    ∀ d : ℕ, 3 ≤ d → ∃ m s : ℕ, (m = 3 ∨ m = 4) ∧ HasWalk d m s ∧
    IsLeast {L : ℕ | ∃ a b : ℕ, HasWalk d a b ∧ L = a*b} (m*s) := by
  intro d hd
  let P (t : ℕ) : Prop := ∃ m s, (m = 3 ∨ m = 4) ∧ HasWalk d m s ∧ t = m*s
  have h0 : P (upper d) := by
    obtain ⟨m,s,hm,h,he⟩ := upper_walk d hd
    exact ⟨m,s,hm,h,he.symm⟩
  classical
  have hex : ∃ t, P t := ⟨_, h0⟩
  obtain ⟨m,s,hm,hw,he⟩ := Nat.find_spec hex
  refine ⟨m,s,hm,hw,⟨⟨m,s,hw,rfl⟩, ?_⟩⟩
  rintro _ ⟨a,b,hab,rfl⟩
  rw [← he]
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a from by
    have ha := hab.1
    omega) with h | h | h | h | h
  · exact False.elim (one_not_walk (by omega) (h ▸ hab))
  · exact False.elim (two_not_walk (h ▸ hab))
  · exact Nat.find_min' hex ⟨a,b,Or.inl h,hab,rfl⟩
  · exact Nat.find_min' hex ⟨a,b,Or.inr h,hab,rfl⟩
  · exact (Nat.find_min' hex h0).trans (large_walk_lower hab h)

end OMA.A385525

theorem OMA.solution : type_of% @OMA.S_oeis_a385525.main :=
  OMA.A385525.complete
