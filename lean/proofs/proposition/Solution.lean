-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Digit.QuadraticZeckendorfComplexityRefutation

open D5.S1.Digit.QuadraticZeckendorfComplexityRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro proposed
  unfold wishpool_target_prop at proposed
  let P : Polynomial ℤ := Polynomial.X ^ 2
  have hMonic : P.Monic := Polynomial.monic_X_pow 2
  have hDegree : P.natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hNonneg : ∀ n : ℕ, 0 ≤ P.eval (n : ℤ) := by
    intro n
    dsimp only [P]
    rw [Polynomial.eval_X_pow]
    positivity
  obtain ⟨_, C, _, hC, N₀, _, hBounds⟩ := proposed P hMonic (by omega) hNonneg
  have hBits : polynomialBit P = squareBit := by
    funext n
    unfold polynomialBit squareBit
    dsimp only [P]
    rw [Polynomial.eval_X_pow, ← Nat.cast_pow, Int.toNat_natCast]
  have hUpper (N : ℕ) (hN : N₀ ≤ N) :
      (complexity squareBit N : ℝ) ≤ C * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := (hBounds N hN).2
    change (complexity (polynomialBit P) N : ℝ) ≤
      C * (N : ℝ) ^ (1 / (2 * P.natDegree) : ℝ) at h
    rw [hBits, hDegree] at h
    convert h using 2 <;> norm_num
  let K : ℝ := (5 : ℝ) ^ (1 / 3 : ℝ) * Real.goldenRatio ^ 6
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((K * C) ^ (12 : ℕ))
  let N := max n (max (prefixLength 8) N₀)
  have hnN : n ≤ N := le_max_left _ _
  have hPower : (K * C) ^ 12 < (N : ℝ) := hn.trans_le (by exact_mod_cast hnN)
  have hNPos : 0 < (N : ℝ) := (by positivity : 0 ≤ (K * C) ^ 12).trans_lt hPower
  have hRoot := Real.rpow_lt_rpow (by positivity : 0 ≤ (K * C) ^ 12) hPower
    (by norm_num : (0 : ℝ) < 1 / 12)
  rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul (by positivity)] at hRoot
  norm_num at hRoot
  have hScale : K * C * (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (1 / 3 : ℝ) = 1 / 12 + 1 / 4 by norm_num, Real.rpow_add hNPos]
    exact mul_lt_mul_of_pos_right hRoot (by positivity)
  have hCubeRoot := square_complexity_lower (N := N) ((le_max_left _ N₀).trans (le_max_right n _))
  have hLower : (N : ℝ) ^ (1 / 3 : ℝ) < (complexity squareBit N : ℝ) * K :=
    (div_lt_iff₀ hK).mp hCubeRoot
  have hUpperScaled := mul_le_mul_of_nonneg_right
    (hUpper N ((le_max_right (prefixLength 8) N₀).trans (le_max_right n _))) hK.le
  nlinarith
