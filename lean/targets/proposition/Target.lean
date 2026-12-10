import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let fits (s : ℕ → ZMod 2) (N m : ℕ) : Prop :=
    ∃ p : MvPolynomial (Fin m) (ZMod 2),
      ∀ i : ℕ, i + m < N → s (i + m) = MvPolynomial.eval (fun j => s (i + j.val)) p
  let complexity (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
    if N < 2 then 0
    else if ∀ i < N - 1, s i = s 0 then
      if s (N - 1) = s 0 then 0 else N - 1
    else
      Nat.find (show ∃ m, 0 < m ∧ fits s N m from
        ⟨N + 1, by omega, 0, fun i hi => by omega⟩)
  let polynomialBit (P : Polynomial ℤ) (n : ℕ) : ZMod 2 :=
    (Nat.zeckendorf (P.eval (n : ℤ)).toNat).length
  exact ∀ P : Polynomial ℤ, P.Monic → 2 ≤ P.natDegree →
    (∀ n : ℕ, 0 ≤ P.eval (n : ℤ)) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      c * (N : ℝ) ^ (1 / (2 * P.natDegree) : ℝ) ≤
          (complexity (polynomialBit P) N : ℝ) ∧
      (complexity (polynomialBit P) N : ℝ) ≤ C * (N : ℝ) ^ (1 / (2 * P.natDegree) : ℝ)
