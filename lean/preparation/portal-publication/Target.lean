import Mathlib

-- The one-based nth prime p_n of the source ("Let $p_n$ be the $n$th prime,
-- with $p_1=2$"); Mathlib's `Nat.nth Nat.Prime` is zero-based.
noncomputable def hannaC3Prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

-- Equation (eq:shift), A393866: u_0 = 1 and
-- [x^n] U^{p_n} = p_n [x^{n-1}] U^{p_n} for n ≥ 1.
def hannaC3Shift (U : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 U = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n (U ^ hannaC3Prime n) =
        (hannaC3Prime n : ℚ) * PowerSeries.coeff (n - 1) (U ^ hannaC3Prime n)

-- Refutation of A393866 rev. 17, FORMULA (2) ("[x^n] U'/U ≡ 0 (mod p_n) for n > 1"):
-- the series of (eq:shift) exists, and for it [x^2] U'/U = 25, so the printed
-- degree-n congruence fails (at n = 2, since 3 ∤ 25).
def wishpool_target_prop : Prop :=
  (∃ U : PowerSeries ℚ, hannaC3Shift U) ∧
  ∀ U : PowerSeries ℚ, hannaC3Shift U →
    PowerSeries.coeff 2 (PowerSeries.derivativeFun U * U⁻¹) = 25 ∧
    ¬ (∀ n : ℕ, 1 < n →
      ∃ z : ℤ, PowerSeries.coeff n (PowerSeries.derivativeFun U * U⁻¹) =
        (hannaC3Prime n : ℚ) * (z : ℚ))
