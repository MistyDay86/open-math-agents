import OMAStatements.S_oeis_a351495
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite

namespace A351495

open Filter Finset
open scoped BigOperators
open OMA.S_oeis_a351495

private lemma missing_prime (x : ℕ) (hx : 0 < x) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ x := by
  obtain ⟨p, hxp, hp⟩ := Nat.exists_infinite_primes (x + 1)
  exact ⟨p, hp, fun hd => by have := Nat.le_of_dvd hx hd; omega⟩

private lemma fresh_multiple (p : ℕ) (hp : 0 < p) (s : Finset ℕ) :
    ∃ m : ℕ, 0 < m ∧ p ∣ m ∧ m ∉ s := by
  let b := s.sup id
  have hlarge : b < p * (b + 1) := by
    have h := Nat.mul_le_mul_right (b + 1) (show 1 ≤ p by omega)
    omega
  refine ⟨p * (b + 1), by omega, dvd_mul_right _ _, ?_⟩
  intro hm
  exact (not_le_of_gt hlarge) (Finset.le_sup (f := id) hm)

private noncomputable def state : ℕ → {x : ℕ // 0 < x} × Finset ℕ
  | 0 => (⟨1, by decide⟩, {1})
  | n + 1 =>
    let prev := state n
    let p := Nat.find (missing_prime prev.1.val prev.1.property)
    let h := fresh_multiple p (Nat.find_spec (missing_prime prev.1.val prev.1.property)).1.pos prev.2
    let m := Nat.find h
    (⟨m, (Nat.find_spec h).1⟩, insert m prev.2)

private noncomputable def term (n : ℕ) : ℕ := (state n).1.val

private lemma seen_iff (n m : ℕ) : m ∈ (state n).2 ↔ ∃ i ≤ n, term i = m := by
  induction n with
  | zero =>
    change m ∈ ({1} : Finset ℕ) ↔ ∃ i ≤ 0, term i = m
    simp only [Finset.mem_singleton, Nat.le_zero, exists_eq_left]
    exact eq_comm
  | succ n ih =>
    have hs : (state (n + 1)).2 = insert (term (n + 1)) (state n).2 := rfl
    rw [hs, Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨i, hi, he⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = n + 1
      · exact Or.inl (by simpa [h] using he.symm)
      · exact Or.inr ⟨i, by omega, he⟩

private lemma term_greedy : Greedy term := by
  refine ⟨rfl, ?_⟩
  intro n
  let hp := missing_prime (term n) (state n).1.property
  let p := Nat.find hp
  let hm := fresh_multiple p (Nat.find_spec hp).1.pos (state n).2
  have hterm : term (n + 1) = Nat.find hm := rfl
  refine ⟨p, ⟨Nat.find_spec hp, fun q hq => Nat.find_min' hp hq⟩, ?_⟩
  rw [hterm]
  have hmem := Nat.find_spec hm
  refine ⟨⟨hmem.1, hmem.2.1, ?_⟩, ?_⟩
  · intro i hi he
    exact hmem.2.2 ((seen_iff n _).2 ⟨i, hi, he⟩)
  · rintro m ⟨hmpos, hmdvd, hnew⟩
    apply Nat.find_min' hm
    exact ⟨hmpos, hmdvd, fun hseen => by
      obtain ⟨i, hi, he⟩ := (seen_iff n m).1 hseen
      exact hnew i hi he⟩

private lemma finite_prefix (b : ℕ) : (Set.Iic b).Finite := by
  refine (Finset.range (b + 1)).finite_toSet.subset ?_
  intro n hn
  exact Finset.mem_range.2 (Nat.lt_succ_of_le hn)

private lemma above_value {a : ℕ → ℕ} (hinj : Function.Injective a) (b : ℕ) :
    ∀ᶠ n in atTop, b < a n := by
  have hfin : {n : ℕ | a n ∈ Set.Iic b}.Finite :=
    (finite_prefix b).preimage hinj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact eventually_atTop.2 ⟨N + 1, fun n hn => by
    by_contra! h
    have := hN (show n ∈ {i : ℕ | a i ∈ Set.Iic b} from h)
    omega⟩

private lemma le_prefix_bound (a : ℕ → ℕ) (N i : ℕ) (hi : i ≤ N) :
    a i ≤ (Finset.range (N + 1)).sup a :=
  Finset.le_sup (Finset.mem_range.2 (by omega))

private lemma greedy_permutation (a : ℕ → ℕ) (ha : Greedy a) :
    Function.Injective a ∧ Set.range a = Set.Ioi 0 := by
  classical
  choose p hprime hnext using ha.2
  have hpos (n : ℕ) : 0 < a n := by
    cases n with
    | zero => simp [ha.1]
    | succ n => exact (hnext n).1.1
  have hlater {i j : ℕ} (hij : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact (hnext j).1.2.2 i (by omega)
  have hinj : Function.Injective a := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hlater h he)
    · exact h
    · exact False.elim (hlater h he.symm)
  have covers (q : ℕ) (hfreq : ∃ᶠ n in atTop, p n = q) (m : ℕ)
      (hm : 0 < m) (hqm : q ∣ m) : m ∈ Set.range a := by
    by_contra habsent
    have hsmall : ∀ᶠ n in atTop, p n ≠ q := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (above_value hinj m)
      refine eventually_atTop.2 ⟨N, fun n hn he => ?_⟩
      have hb := (hnext n).2 (show m ∈ {v : ℕ | 0 < v ∧ p n ∣ v ∧ ∀ i ≤ n, a i ≠ v} from
        ⟨hm, he.symm ▸ hqm, fun i _ hi => habsent ⟨i, hi⟩⟩)
      exact (not_le_of_gt (hN (n + 1) (by omega))) hb
    exact hfreq hsmall
  -- If requests for 2 stop, all subsequent values are even. A request for a
  -- new odd prime would output that prime itself, so only finitely many
  -- primes could be requested. One repeated request then forces an odd term.
  have two_frequent : ∃ᶠ n in atTop, p n = 2 := by
    by_contra h
    have hnever : ∀ᶠ n in atTop, p n ≠ 2 := not_frequently.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.1 hnever
    have heven (n : ℕ) (hn : N ≤ n) : 2 ∣ a n := by
      by_contra hd
      have hle := (hprime n).2 (show 2 ∈ {q : ℕ | q.Prime ∧ ¬ q ∣ a n} from ⟨Nat.prime_two, hd⟩)
      have := (hprime n).1.1.two_le
      exact hN n hn (by omega)
    let b := max 2 ((Finset.range (N + 1)).sup a)
    have hbound (n : ℕ) (hn : N ≤ n) : p n ≤ b := by
      by_contra! hbig
      have hodd : ¬ 2 ∣ p n := by
        intro hd
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime n).1.1).1 hd
        have : 2 ≤ b := le_max_left _ _
        omega
      have hnew (i : ℕ) (_ : i ≤ n) : a i ≠ p n := by
        intro hi
        by_cases hNi : N ≤ i
        · exact hodd (hi ▸ heven i hNi)
        · have hsmall := le_prefix_bound a N i (by omega)
          have : (Finset.range (N + 1)).sup a ≤ b := le_max_right _ _
          omega
      have hle := (hnext n).2 (show p n ∈ {v : ℕ | 0 < v ∧ p n ∣ v ∧ ∀ i ≤ n, a i ≠ v} from
        ⟨(hprime n).1.1.pos, dvd_refl _, hnew⟩)
      have heq := le_antisymm hle (Nat.le_of_dvd (hpos (n + 1)) (hnext n).1.2.1)
      exact hodd (heq ▸ heven (n + 1) (by omega))
    have no_freq (q : ℕ) : ∀ᶠ n in atTop, p n ≠ q := by
      by_contra hq
      have hfreq : ∃ᶠ n in atTop, p n = q := hq
      have hqprime : q.Prime := by
        obtain ⟨n, hn⟩ := hfreq.exists
        exact hn ▸ (hprime n).1.1
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hfreq hnever
      have hodd (m : ℕ) (hm : 0 < m) (hqm : q ∣ m) (hm2 : ¬ 2 ∣ m) : m ≤ b := by
        obtain ⟨i, hi⟩ := covers q hfreq m hm hqm
        have hiN : i ≤ N := by
          by_contra! hgt
          exact hm2 (hi ▸ heven i (by omega))
        exact hi ▸ (le_prefix_bound a N i hiN).trans (le_max_right _ _)
      let m := q * (2 * b + 1)
      have hmod : ¬ 2 ∣ m := by
        intro hd
        rcases Nat.prime_two.dvd_mul.1 hd with hdq | hdb
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqprime).1 hdq).symm
        · omega
      have hm := hodd m (Nat.mul_pos hqprime.pos (by omega)) (dvd_mul_right _ _) hmod
      have hlarge := Nat.mul_le_mul_right (2 * b + 1) (show 1 ≤ q from hqprime.pos)
      dsimp [m] at hm
      omega
    have hnone : ∀ᶠ n in atTop, ∀ q ∈ Set.Iic b, p n ≠ q :=
      (eventually_all_finite (finite_prefix b)).2 fun q _ => no_freq q
    have hbad := (eventually_ge_atTop N).and hnone
    obtain ⟨n, hn, hn'⟩ := hbad.exists
    exact hn' (p n) (hbound n hn) rfl
  -- Every even number now occurs. For q > 2, pick even numbers divisible
  -- by all smaller primes and coprime to q, arbitrarily far out in the range.
  have all_frequent (q : ℕ) (hq : q.Prime) : ∃ᶠ n in atTop, p n = q := by
    by_cases hq2 : q = 2
    · simpa [hq2] using two_frequent
    by_contra h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.mp h)
    let S := (Finset.range q).filter Nat.Prime
    let P := ∏ r ∈ S, r
    have hP : 0 < P := Finset.prod_pos fun r hr => (Finset.mem_filter.1 hr).2.pos
    have hdvd (r : ℕ) (hr : r.Prime) (hrq : r < q) : r ∣ P :=
      Finset.dvd_prod_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_range.2 hrq, hr⟩)
    have hnq : ¬ q ∣ P := by
      intro hd
      obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
      obtain ⟨hrq, hrp⟩ := Finset.mem_filter.1 hr
      have he := (Nat.prime_dvd_prime_iff_eq hq hrp).1 hqr
      have := Finset.mem_range.1 hrq
      omega
    let b := (Finset.range (N + 1)).sup a
    let m := P * (q * b + 1)
    have hmpos : 0 < m := Nat.mul_pos hP (by omega)
    have hm2 : 2 ∣ m := (hdvd 2 Nat.prime_two (by have := hq.two_le; omega)).trans (dvd_mul_right _ _)
    have hmq : ¬ q ∣ m := by
      intro hd
      rcases hq.dvd_mul.1 hd with hqP | hqB
      · exact hnq hqP
      · have h1 : q ∣ 1 := by
          simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hqB (dvd_mul_right q b)
        exact hq.not_dvd_one h1
    obtain ⟨i, hi⟩ := covers 2 two_frequent m hmpos hm2
    have hiN : N ≤ i := by
      by_contra! hlt
      have hsmall : a i ≤ b := le_prefix_bound a N i (by omega)
      have hlarge : b < m := calc
        b < q * b + 1 := Nat.lt_succ_of_le (calc
          b = 1 * b := (Nat.one_mul b).symm
          _ ≤ q * b := Nat.mul_le_mul_right b hq.pos)
        _ = 1 * (q * b + 1) := (Nat.one_mul _).symm
        _ ≤ m := Nat.mul_le_mul_right (q * b + 1) hP
      exact (not_le_of_gt hlarge) (hi ▸ hsmall)
    have hle := (hprime i).2 (show q ∈ {r : ℕ | r.Prime ∧ ¬ r ∣ a i} from ⟨hq, hi.symm ▸ hmq⟩)
    have hge : q ≤ p i := by
      by_contra! hlt
      have hpd : p i ∣ m := (hdvd (p i) (hprime i).1.1 hlt).trans (dvd_mul_right _ _)
      exact (hprime i).1.2 (hi.symm ▸ hpd)
    exact hN i hiN (le_antisymm hle hge)
  refine ⟨hinj, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hpos n
  · intro m hm
    have hmpos : 0 < m := hm
    by_cases hm1 : m = 1
    · exact ⟨0, ha.1.trans hm1.symm⟩
    · have hp := Nat.minFac_prime hm1
      exact covers _ (all_frequent _ hp) m hmpos (Nat.minFac_dvd m)

end A351495

theorem OMA.solution : type_of% @OMA.S_oeis_a351495.main :=
  ⟨⟨A351495.term, A351495.term_greedy⟩, A351495.greedy_permutation⟩
