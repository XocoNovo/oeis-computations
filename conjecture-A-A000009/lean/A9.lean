import Mathlib
import CompDefs

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology

namespace A9

/-- strict partition count, same definition as the site's statement -/
def q (n : ℕ) : ℕ := (Nat.Partition.distincts n).card

noncomputable def eP (n : ℕ) : ℤ := coeff n (pentagonalSeries ℤ)

theorem hasProd_D :
    HasProd (fun i ↦ (1 + X ^ (i + 1) : ℤ⟦X⟧)) (PowerSeries.mk fun n ↦ (q n : ℤ)) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (R := ℤ) (m := 2) (by norm_num)
  simp only [Nat.Partition.countRestricted_two] at h
  have heq : (fun i ↦ ∑ j ∈ range 2, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) = fun i ↦ 1 + X ^ (i + 1) := by
    funext i; simp [Finset.sum_range_succ]
  rw [heq] at h
  exact h

theorem eventually_coeff_D (n : ℕ) :
    ∀ᶠ s in atTop, coeff n (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)) = (q n : ℤ) := by
  have h := hasProd_D
  rw [HasProd, SummationFilter.unconditional_filter, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have := h n
  rw [coeff_mk, nhds_discrete, tendsto_pure] at this
  exact this

theorem eventually_coeff_E (n : ℕ) :
    ∀ᶠ s in atTop, coeff n (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = eP n :=
  coeff_prod_one_sub_X_pow_eventually_eq ℤ n

/-- The coefficient identity `Q(x) E(x) = E(x^2)`. -/
theorem key (n : ℕ) :
    ∑ ij ∈ antidiagonal n, (q ij.1 : ℤ) * eP ij.2 = if 2 ∣ n then eP (n / 2) else 0 := by
  have hD : ∀ᶠ s in atTop, ∀ i ∈ range (n + 1),
      coeff i (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)) = (q i : ℤ) :=
    (eventually_all_finset _).2 fun i _ ↦ eventually_coeff_D i
  have hE : ∀ᶠ s in atTop, ∀ i ∈ range (n + 1),
      coeff i (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = eP i :=
    (eventually_all_finset _).2 fun i _ ↦ eventually_coeff_E i
  obtain ⟨s, hs1, hs2⟩ := (hD.and hE).exists
  have hprod : (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)) * ∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)
      = expand 2 two_ne_zero (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) := by
    rw [← prod_mul_distrib, map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [map_sub, map_one, map_pow, expand_X]
    ring
  have hc := congrArg (coeff n) hprod
  rw [coeff_mul, coeff_expand] at hc
  have hL : ∑ ij ∈ antidiagonal n, (q ij.1 : ℤ) * eP ij.2 =
      ∑ p ∈ antidiagonal n, coeff p.1 (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)) *
        coeff p.2 (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) := by
    refine sum_congr rfl fun ij hij ↦ ?_
    have h1 : ij.1 ∈ range (n + 1) := by
      rw [HasAntidiagonal.mem_antidiagonal] at hij; rw [mem_range]; omega
    have h2 : ij.2 ∈ range (n + 1) := by
      rw [HasAntidiagonal.mem_antidiagonal] at hij; rw [mem_range]; omega
    rw [hs1 _ h1, hs2 _ h2]
  rw [hL, hc]
  split_ifs with h
  · rw [hs2 _ (by rw [mem_range]; omega)]
  · rfl


/-! ## Truncated evaluation -/

section Eval
variable {R : Type*} [CommRing R]

theorem eval_eq_eval_trunc (z : R) (T : ℕ) (hz : z ^ T = 0) (p : Polynomial ℤ) :
    p.eval₂ (Int.castRingHom R) z = (trunc T (p : ℤ⟦X⟧)).eval₂ (Int.castRingHom R) z := by
  have hdvd : (Polynomial.X : Polynomial ℤ) ^ T ∣ p - trunc T (p : ℤ⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  have : p = trunc T (p : ℤ⟦X⟧) + Polynomial.X ^ T * r := by rw [← hr]; ring
  conv_lhs => rw [this]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hz, zero_mul, add_zero]

/-- `D(z) E(z) = E(z^2)` truncated, in any ring where `z^T = 0`. -/
theorem packed_identity (z : R) (T : ℕ) (hz : z ^ T = 0) :
    (∑ n ∈ range T, (q n : R) * z ^ n) * (∑ n ∈ range T, (eP n : R) * z ^ n) =
      ∑ n ∈ range T, ((if 2 ∣ n then eP (n / 2) else 0 : ℤ) : R) * z ^ n := by
  set D : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (q n : ℤ)
  set E : ℤ⟦X⟧ := pentagonalSeries ℤ
  have hDE : D * E = PowerSeries.mk fun n ↦ (if 2 ∣ n then eP (n / 2) else 0 : ℤ) := by
    ext n
    rw [coeff_mul, coeff_mk, ← key n]
    refine sum_congr rfl fun ij _ ↦ ?_
    simp [D, E, eP]
  have h1 := eval₂_trunc_eq_sum_range z (Int.castRingHom R) T D
  have h2 := eval₂_trunc_eq_sum_range z (Int.castRingHom R) T E
  have h3 := eval₂_trunc_eq_sum_range z (Int.castRingHom R) T (D * E)
  simp only [D, coeff_mk, eq_intCast, Int.cast_natCast] at h1
  simp only [E] at h2
  rw [hDE] at h3
  simp only [coeff_mk, eq_intCast] at h3
  have h2' : (∑ n ∈ range T, (eP n : R) * z ^ n) =
      (trunc T E).eval₂ (Int.castRingHom R) z := by rw [h2]; simp [eP, E]
  rw [← h1, h2', ← h3, ← hDE, ← Polynomial.eval₂_mul, eval_eq_eval_trunc z T hz,
    Polynomial.coe_mul, trunc_trunc_mul_trunc]

end Eval

/-! ## Pentagonal sums in computable form -/


theorem pentagonal_natCast (j : ℕ) : pentagonal (j : ℤ) = gp j := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_pentagonal, gp, Int.natCast_ediv]
  rcases j with _ | j
  · simp
  · congr 1
    push_cast [Nat.cast_sub (show 1 ≤ 3 * (j + 1) by omega)]
    ring

theorem pentagonal_neg_natCast (j : ℕ) : pentagonal (-(j : ℤ)) = gm j := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_pentagonal, gm, Int.natCast_ediv]
  congr 1
  push_cast
  ring

theorem sq_le_pentagonal (k : ℤ) : k * k ≤ (pentagonal k : ℤ) := by
  have h := two_mul_natCast_pentagonal k
  nlinarith [sq_nonneg k, abs_nonneg k, sq_abs k, abs_mul_abs_self k]

theorem abs_le_of_pentagonal_lt {k : ℤ} {U K : ℕ} (hK : U ≤ (K + 1) * (K + 1))
    (h : pentagonal k < U) : -(K : ℤ) ≤ k ∧ k ≤ K := by
  have h1 := sq_le_pentagonal k
  have h2 : (pentagonal k : ℤ) < (K + 1) * (K + 1) := by exact_mod_cast lt_of_lt_of_le h hK
  constructor <;> nlinarith

theorem sum_Icc_symm {R : Type*} [AddCommMonoid R] (f : ℤ → R) (K : ℕ) :
    ∑ k ∈ Icc (-(K : ℤ)) K, f k = f 0 + ∑ j ∈ range K, (f (j + 1) + f (-((j : ℤ) + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hs : Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert ((K : ℤ) + 1) (insert (-((K : ℤ) + 1)) (Icc (-(K : ℤ)) K)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hs, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    abel

theorem coeff_pent (k : ℤ) : eP (pentagonal k) = (Int.negOnePow k : ℤ) := by
  unfold eP; rw [coeff_pentagonalSeries_pentagonal]; rfl

/-- signed pentagonal sum over integers -/
theorem pent_sum_int {R : Type*} [CommRing R] (c : R) (U K : ℕ) (hK : U ≤ (K + 1) * (K + 1)) :
    ∑ n ∈ range U, (eP n : R) * c ^ n =
      ∑ k ∈ (Icc (-(K : ℤ)) K).filter (fun k ↦ pentagonal k < U),
        ((Int.negOnePow k : ℤ) : R) * c ^ pentagonal k := by
  set S := (Icc (-(K : ℤ)) K).filter (fun k ↦ pentagonal k < U)
  have hinj : Set.InjOn pentagonal S := fun x _ y _ h ↦ pentagonal_injective h
  calc ∑ n ∈ range U, (eP n : R) * c ^ n
      = ∑ n ∈ S.image pentagonal, (eP n : R) * c ^ n := by
        symm
        apply sum_subset
        · intro n hn
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hn
          exact mem_range.2 (mem_filter.1 hk).2
        · intro n hn hn'
          by_cases h : ∃ k, pentagonal k = n
          · obtain ⟨k, rfl⟩ := h
            exfalso; apply hn'
            refine mem_image.2 ⟨k, mem_filter.2 ⟨?_, mem_range.1 hn⟩, rfl⟩
            exact mem_Icc.2 (abs_le_of_pentagonal_lt hK (mem_range.1 hn))
          · rw [eP, coeff_pentagonalSeries_eq_zero ℤ (by simpa using h)]
            simp
    _ = ∑ k ∈ S, (eP (pentagonal k) : R) * c ^ pentagonal k := sum_image hinj
    _ = _ := sum_congr rfl fun k _ ↦ by rw [coeff_pent]





theorem list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ((List.range K).map f).sum = ∑ j ∈ range K, f j := by
  induction K with
  | zero => simp
  | succ K ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem pent_sum_nat {R : Type*} [CommRing R] (c U K : ℕ) (hU : 0 < U)
    (hK : U ≤ (K + 1) * (K + 1)) :
    ∑ n ∈ range U, (eP n : R) * (c : R) ^ n = (penPos c U K : R) - (penNeg c U K : R) := by
  rw [pent_sum_int (c : R) U K hK, sum_filter, sum_Icc_symm, penPos, penNeg]
  rw [list_sum_range, list_sum_range]
  push_cast
  rw [add_sub_assoc, ← sum_sub_distrib]
  congr 1
  · simp [show pentagonal 0 = 0 from rfl, hU]
  · refine sum_congr rfl fun j _ ↦ ?_
    have e1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, pentagonal_natCast, pentagonal_neg_natCast, Int.negOnePow_neg]
    rw [show ((Int.negOnePow ((j + 1 : ℕ) : ℤ) : ℤ) : R) = (-1) ^ (j + 1) by
      rw [Int.coe_negOnePow_natCast]; push_cast; rfl]
    unfold contrib
    rcases Nat.mod_two_eq_zero_or_one (j + 1) with h | h
    · have he : Even (j + 1) := Nat.even_iff.2 h
      rw [he.neg_one_pow, if_pos h, if_neg (show ¬ (j + 1) % 2 = 1 by omega)]
      push_cast
      split_ifs <;> simp
    · have ho : Odd (j + 1) := Nat.odd_iff.2 h
      rw [ho.neg_one_pow, if_neg (show ¬ (j + 1) % 2 = 0 by omega), if_pos h]
      push_cast
      split_ifs <;> simp <;> ring


theorem sum_even {R : Type*} [AddCommMonoid R] (f : ℕ → R) (T : ℕ) :
    ∑ n ∈ range T, (if 2 ∣ n then f (n / 2) else 0) = ∑ m ∈ range ((T + 1) / 2), f m := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd T with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [if_pos ⟨r, by omega⟩, show (T + 1 + 1) / 2 = (T + 1) / 2 + 1 by omega, sum_range_succ,
        show T / 2 = (T + 1) / 2 by omega]
    · rw [if_neg (by omega), add_zero, show (T + 1 + 1) / 2 = (T + 1) / 2 by omega]

theorem eP_zero : eP 0 = 1 := by
  have := coeff_pent 0
  rwa [show pentagonal 0 = 0 from rfl, Int.negOnePow_zero] at this

/-- Main packed congruence. -/
theorem packed_modEq (b T K Qp : ℕ) (hT : 0 < T) (hK : T ≤ (K + 1) * (K + 1))
    (hcheck : (Qp * penPos (2 ^ b) T K + penNeg ((2 ^ b) ^ 2) ((T + 1) / 2) K) % (2 ^ b) ^ T =
      (Qp * penNeg (2 ^ b) T K + penPos ((2 ^ b) ^ 2) ((T + 1) / 2) K) % (2 ^ b) ^ T) :
    Qp ≡ ∑ n ∈ range T, q n * (2 ^ b) ^ n [MOD (2 ^ b) ^ T] := by
  set B := 2 ^ b
  set R := ZMod (B ^ T)
  set z : R := (B : R)
  have hz : z ^ T = 0 := by
    simp only [z]; rw [← Nat.cast_pow, ZMod.natCast_self]
  have hK2 : (T + 1) / 2 ≤ (K + 1) * (K + 1) := le_trans (by omega) hK
  have hE := pent_sum_nat (R := R) B T K hT hK
  have hE2 := pent_sum_nat (R := R) (B ^ 2) ((T + 1) / 2) K (by omega) hK2
  have hid := packed_identity z T hz
  rw [← ZMod.natCast_eq_natCast_iff]
  have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).2 hcheck
  push_cast at hc
  -- E(z^2) in terms of the even reindexing
  have hE2' : ∑ n ∈ range T, ((if 2 ∣ n then eP (n / 2) else 0 : ℤ) : R) * z ^ n =
      (penPos (B ^ 2) ((T + 1) / 2) K : R) - (penNeg (B ^ 2) ((T + 1) / 2) K : R) := by
    rw [← hE2, ← sum_even]
    refine sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ two_pos, pow_mul]; push_cast; ring
    · simp
  rw [hE2'] at hid
  set Ez := ∑ n ∈ range T, (eP n : R) * z ^ n
  have hunit : IsUnit Ez := by
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    have : Ez = 1 + z * ∑ n ∈ range T', (eP (n + 1) : R) * z ^ n := by
      simp only [Ez]; rw [sum_range_succ', mul_sum, eP_zero]
      simp only [Int.cast_one, pow_zero, mul_one]
      rw [add_comm]; congr 1; refine sum_congr rfl fun n _ ↦ ?_; ring
    rw [this]
    apply IsNilpotent.isUnit_one_add
    exact ⟨T' + 1, by rw [mul_pow, hz, zero_mul]⟩
  have hEz : Ez = (penPos B T K : R) - penNeg B T K := hE
  have hQ : (Qp : R) * Ez = (∑ n ∈ range T, (q n : R) * z ^ n) * Ez := by
    rw [hid, hEz]
    linear_combination hc
  have := hunit.mul_left_injective hQ
  rw [this]
  push_cast
  rfl


theorem abs_eP_le_one (n : ℕ) : |eP n| ≤ 1 := by
  by_cases h : ∃ k, pentagonal k = n
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_pent]
    rcases Int.isUnit_iff.1 (Int.negOnePow k).isUnit with h | h <;> rw [h] <;> simp
  · rw [eP, coeff_pentagonalSeries_eq_zero ℤ (by simpa using h)]; simp

theorem sum_abs_eP (U K : ℕ) (hK : U ≤ (K + 1) * (K + 1)) :
    ∑ n ∈ range U, |eP n| ≤ 2 * K + 1 := by
  set S := (Icc (-(K : ℤ)) K).filter (fun k ↦ pentagonal k < U)
  have hinj : Set.InjOn pentagonal S := fun x _ y _ h ↦ pentagonal_injective h
  calc ∑ n ∈ range U, |eP n|
      = ∑ n ∈ S.image pentagonal, |eP n| := by
        symm
        apply sum_subset
        · intro n hn
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hn
          exact mem_range.2 (mem_filter.1 hk).2
        · intro n hn hn'
          by_cases h : ∃ k, pentagonal k = n
          · obtain ⟨k, rfl⟩ := h
            exfalso; apply hn'
            refine mem_image.2 ⟨k, mem_filter.2 ⟨?_, mem_range.1 hn⟩, rfl⟩
            exact mem_Icc.2 (abs_le_of_pentagonal_lt hK (mem_range.1 hn))
          · rw [eP, coeff_pentagonalSeries_eq_zero ℤ (by simpa using h)]
            simp
    _ ≤ ∑ n ∈ S.image pentagonal, (1 : ℤ) := sum_le_sum fun n _ ↦ abs_eP_le_one n
    _ = (S.image pentagonal).card := by simp
    _ ≤ (Icc (-(K : ℤ)) K).card := by
        exact_mod_cast card_image_le.trans (card_filter_le _ _)
    _ = 2 * K + 1 := by simp; omega

theorem q_rec (n : ℕ) :
    (q n : ℤ) = (if 2 ∣ n then eP (n / 2) else 0) - ∑ i ∈ range n, (q i : ℤ) * eP (n - i) := by
  have h := key n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at h
  simp only [Nat.sub_self, eP_zero, mul_one] at h
  linarith

theorem q_le (T K H n : ℕ) (hn : n < T) (hK : T ≤ (K + 1) * (K + 1))
    (hq : ∀ i < n, q i ≤ H) : q n ≤ 1 + (2 * K + 1) * H := by
  have h := q_rec n
  have h1 : (if 2 ∣ n then eP (n / 2) else 0) ≤ 1 := by
    split_ifs
    · exact (abs_le.1 (abs_eP_le_one _)).2
    · norm_num
  have h2 : -(∑ i ∈ range n, (q i : ℤ) * eP (n - i)) ≤ H * ∑ j ∈ range T, |eP j| := by
    rw [← sum_neg_distrib]
    calc ∑ i ∈ range n, -((q i : ℤ) * eP (n - i))
        ≤ ∑ i ∈ range n, (H : ℤ) * |eP (n - i)| := by
          refine sum_le_sum fun i hi ↦ ?_
          have hqi : (q i : ℤ) ≤ H := by exact_mod_cast hq i (mem_range.1 hi)
          have := neg_abs_le (eP (n - i))
          nlinarith [abs_nonneg (eP (n - i)), Int.natCast_nonneg (q i),
            neg_le_abs ((q i : ℤ) * eP (n - i)), abs_mul (q i : ℤ) (eP (n - i)),
            abs_of_nonneg (Int.natCast_nonneg (q i))]
      _ = H * ∑ i ∈ range n, |eP (n - i)| := by rw [mul_sum]
      _ ≤ H * ∑ j ∈ range T, |eP j| := by
          apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg H)
          rw [← sum_range_reflect]
          calc ∑ j ∈ range n, |eP (n - (n - 1 - j))|
              = ∑ j ∈ range n, |eP (j + 1)| := by
                refine sum_congr rfl fun j hj ↦ ?_
                rw [show n - (n - 1 - j) = j + 1 by have := mem_range.1 hj; omega]
            _ ≤ ∑ j ∈ range (n + 1), |eP j| := by
                rw [sum_range_succ']; linarith [abs_nonneg (eP 0)]
            _ ≤ ∑ j ∈ range T, |eP j| :=
                sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
                  fun _ _ _ ↦ abs_nonneg _
  have h3 := sum_abs_eP T K hK
  have : (q n : ℤ) ≤ 1 + (2 * K + 1) * H := by nlinarith [Int.natCast_nonneg H]
  exact_mod_cast this

/-- digit `n` of `x` in base `B` -/

theorem mod_pow_eq_sum (B x n : ℕ) : x % B ^ n = ∑ i ∈ range n, dig B x i * B ^ i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, ih, sum_range_succ, dig]; ring

theorem digits_eq (b T K H Qp : ℕ) (hK : T ≤ (K + 1) * (K + 1))
    (hB : 1 + (2 * K + 1) * H < 2 ^ b)
    (hmod : Qp ≡ ∑ n ∈ range T, q n * (2 ^ b) ^ n [MOD (2 ^ b) ^ T])
    (hdig : ∀ n < T, dig (2 ^ b) Qp n ≤ H) :
    ∀ n < T, dig (2 ^ b) Qp n = q n := by
  set B := 2 ^ b
  have hB0 : 0 < B := by positivity
  suffices ∀ n ≤ T, ∀ i < n, dig B Qp i = q i from fun n hn ↦ this T le_rfl n hn
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn i hi
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih' i hi
    -- q i < B
    have hqB : q i < B := by
      have := q_le T K H i (by omega) hK fun j hj ↦ (ih' j hj) ▸ hdig j (by omega)
      omega
    -- reduce modulo B^(i+1)
    have hm : Qp ≡ ∑ n ∈ range T, q n * B ^ n [MOD B ^ (i + 1)] :=
      Nat.ModEq.of_dvd (pow_dvd_pow B (by omega)) hmod
    have hsplit : ∑ n ∈ range T, q n * B ^ n ≡ ∑ n ∈ range (i + 1), q n * B ^ n
        [MOD B ^ (i + 1)] := by
      rw [← sum_range_add_sum_Ico _ (show i + 1 ≤ T by omega)]
      have : B ^ (i + 1) ∣ ∑ n ∈ Ico (i + 1) T, q n * B ^ n :=
        dvd_sum fun n hn ↦ Dvd.dvd.mul_left (pow_dvd_pow B (mem_Ico.1 hn).1) _
      simpa using (Nat.modEq_zero_iff_dvd.2 this).add_left (∑ n ∈ range (i + 1), q n * B ^ n)
    have hlow : ∑ n ∈ range i, q n * B ^ n = Qp % B ^ i := by
      rw [mod_pow_eq_sum]; exact sum_congr rfl fun n hn ↦ by rw [ih' n (mem_range.1 hn)]
    have h1 : Qp % B ^ (i + 1) = Qp % B ^ i + dig B Qp i * B ^ i := by
      rw [Nat.mod_pow_succ, dig]; ring
    have h2 : Qp % B ^ (i + 1) = Qp % B ^ i + q i * B ^ i := by
      have := (Nat.mod_modEq Qp (B ^ (i + 1))).trans (hm.trans hsplit)
      rw [sum_range_succ, hlow] at this
      refine Nat.ModEq.eq_of_lt_of_lt this (Nat.mod_lt _ (by positivity)) ?_
      have := Nat.mod_lt Qp (show 0 < B ^ i by positivity)
      calc Qp % B ^ i + q i * B ^ i < B ^ i + q i * B ^ i := by omega
        _ = (q i + 1) * B ^ i := by ring
        _ ≤ B * B ^ i := Nat.mul_le_mul_right _ hqB
        _ = B ^ (i + 1) := by ring
    have : dig B Qp i * B ^ i = q i * B ^ i := by omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this




/-! ## Digit bound by a bit mask -/


theorem maskD_bit (b h : ℕ) (hhb : h ≤ b) :
    ∀ k n i, n < 2 ^ k → h ≤ i → i < b → (maskD b h k).testBit (n * b + i) = true := by
  intro k
  induction k with
  | zero =>
    intro n i hn hi hib
    have : n = 0 := by simpa using hn
    subst this
    simp [maskD, Nat.testBit_shiftLeft, hi]
    omega
  | succ k ih =>
    intro n i hn hi hib
    simp only [maskD, Nat.testBit_lor, Nat.testBit_shiftLeft]
    by_cases hnk : n < 2 ^ k
    · simp [ih n i hnk hi hib]
    · have h1 : n - 2 ^ k < 2 ^ k := by rw [pow_succ] at hn; omega
      have h2 : n * b + i - 2 ^ k * b = (n - 2 ^ k) * b + i := by
        rw [Nat.sub_mul]
        have : 2 ^ k * b ≤ n * b := Nat.mul_le_mul_right _ (by omega)
        omega
      have h3 : 2 ^ k * b ≤ n * b + i := by
        have : 2 ^ k * b ≤ n * b := Nat.mul_le_mul_right _ (by omega)
        omega
      simp [h2, ih _ i h1 hi hib, h3]

theorem dig_lt (b h k x : ℕ) (hhb : h ≤ b) (hx : x &&& maskD b h k = 0) (n : ℕ)
    (hn : n < 2 ^ k) : dig (2 ^ b) x n < 2 ^ h := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold dig
  rw [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hib : i < b
  · have hm := maskD_bit b h hhb k n i hn hi hib
    have hz : (x &&& maskD b h k).testBit (i + b * n) = false := by rw [hx]; simp
    rw [Nat.testBit_land, show i + b * n = n * b + i by ring, hm] at hz
    simp only [Bool.and_true] at hz
    rw [show i + b * n = n * b + i by ring, hz]; simp
  · simp [hib]

/-! ## Representations as sums of sublists -/

def Rep (L : List ℕ) (n : ℕ) : Prop := ∃ S : List ℕ, S.Sublist L ∧ S.sum = n


theorem sb_rep : ∀ (L : List ℕ) (n : ℕ), (sb L).testBit n = true → Rep L n := by
  intro L
  induction L with
  | nil =>
    intro n hn
    simp only [sb, Nat.testBit_one_eq_true_iff_self_eq_zero] at hn
    exact ⟨[], List.Sublist.slnil, by simp [hn]⟩
  | cons v L ih =>
    intro n hn
    simp only [sb, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hn
    rcases hn with hn | ⟨hvn, hn⟩
    · obtain ⟨S, hS, hs⟩ := ih n hn
      exact ⟨S, hS.cons v, hs⟩
    · obtain ⟨S, hS, hs⟩ := ih _ hn
      exact ⟨v :: S, hS.cons_cons v, by simp [hs]; omega⟩

theorem base_rep (L : List ℕ) (a w : ℕ) (h : (sb L >>> a) % 2 ^ w = 2 ^ w - 1) :
    ∀ n, a ≤ n → n < a + w → Rep L n := by
  intro n han hnw
  apply sb_rep
  have := congrArg (fun z ↦ z.testBit (n - a)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at this
  rw [show a + (n - a) = n by omega] at this
  simpa [show n - a < w by omega] using this


theorem grow_ok (a : ℕ) : ∀ (ts L : List ℕ) (H : ℕ), grow a ts H = true →
    (∀ n, a ≤ n → n ≤ H → Rep L n) → ∀ n, a ≤ n → n ≤ H + ts.sum → Rep (ts.reverse ++ L) n := by
  intro ts
  induction ts with
  | nil => intro L H _ hr; simpa using hr
  | cons t ts ih =>
    intro L H hg hr
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hr' : ∀ n, a ≤ n → n ≤ H + t → Rep (t :: L) n := by
      intro n han hn
      by_cases hnH : n ≤ H
      · obtain ⟨S, hS, hs⟩ := hr n han hnH
        exact ⟨S, hS.cons t, hs⟩
      · obtain ⟨S, hS, hs⟩ := hr (n - t) (by omega) (by omega)
        exact ⟨t :: S, hS.cons_cons t, by simp [hs]; omega⟩
    intro n han hn
    have := ih (t :: L) (H + t) hg.2 hr' n han (by simp at hn; omega)
    simpa using this

/-! ## Pairwise non-divisibility -/

def ND (x y : ℕ) : Prop := ¬ x ∣ y ∧ ¬ y ∣ x


theorem ndOK_pairwise : ∀ L : List ℕ, ndOK L = true → L.Pairwise ND := by
  intro L
  induction L with
  | nil => intro; exact List.Pairwise.nil
  | cons x xs ih =>
    intro h
    simp only [ndOK, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    intro y hy
    have := h.1 y hy
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨fun hd ↦ this.1 (Nat.mod_eq_zero_of_dvd hd), fun hd ↦ this.2 (Nat.mod_eq_zero_of_dvd hd)⟩

/-- A list with good elements, pairwise non-dividing, gives the required family. -/
theorem of_list (P : ℕ → Prop) (S : List ℕ) (hP : ∀ x ∈ S, P x) (hS : S.Pairwise ND) :
    ∃ k : ℕ, ∃ terms : Fin k → ℕ, (∀ i, P (terms i)) ∧ (∑ i, terms i) = S.sum ∧
      (∀ i j, i ≠ j → ¬ terms i ∣ terms j) := by
  refine ⟨S.length, fun i ↦ S[i], fun i ↦ hP _ (List.getElem_mem _), ?_, ?_⟩
  · exact Fin.sum_univ_getElem S
  · intro i j hij
    rw [List.pairwise_iff_getElem] at hS
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (hS i j i.2 j.2 h).1
    · exact (hS j i j.2 i.2 h).2


end A9
