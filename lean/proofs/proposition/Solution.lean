import Target

open PowerSeries Finset

-- Multiplication in degree n isolates the first coefficient of the difference.
private theorem coeffLeadingMul {F G : PowerSeries ℚ} {n : ℕ}
    (hF : ∀ j < n, coeff j F = 0) (hG : coeff 0 G = 1) :
    coeff n (F * G) = coeff n F := by
  rw [coeff_mul, sum_eq_single (n, 0)]
  · simp [hG]
  · intro p hp hpne
    have hsum : p.1 + p.2 = n := by simpa using hp
    have hlt : p.1 < n := by
      obtain ⟨i, j⟩ := p
      change i + j = n at hsum
      change i < n
      by_contra hlt
      apply hpne
      congr 1 <;> omega
    simp [hF _ hlt]
  · simp

private theorem coeffLeadingPower (F G : PowerSeries ℚ) (n p : ℕ)
    (hF : coeff 0 F = 1) (hG : coeff 0 G = 1)
    (h : ∀ j < n, coeff j F = coeff j G) :
    coeff n (F ^ p) - coeff n (G ^ p) = (p : ℚ) * (coeff n F - coeff n G) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hpow (j : ℕ) (hj : j < n) : coeff j (F ^ p - G ^ p) = 0 := by
      rw [map_sub, sub_eq_zero, coeff_pow, coeff_pow]
      apply sum_congr rfl
      intro l hl
      apply prod_congr rfl
      intro i hi
      apply h
      have hsum := (mem_finsuppAntidiag.mp hl).1
      have hli : l i ≤ ∑ k ∈ range p, l k :=
        single_le_sum (fun k hk => Nat.zero_le (l k)) hi
      change ∑ k ∈ range p, l k = j at hsum
      omega
    have hGpow : coeff 0 (G ^ p) = 1 := by
      rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hG, one_pow]
    have hdiff : ∀ j < n, coeff j (F - G) = 0 := by
      intro j hj
      simp [h j hj]
    calc
      _ = coeff n ((F ^ p - G ^ p) * F + (F - G) * G ^ p) := by
        rw [← map_sub, pow_succ, pow_succ]
        congr 1
        ring
      _ = _ := by
        rw [map_add, coeffLeadingMul hpow hF, coeffLeadingMul hdiff hGpow, map_sub, map_sub, ih]
        push_cast
        ring

private theorem earlierPowerCoeffs (F G : PowerSeries ℚ) (hF : coeff 0 F = 1)
    (hG : coeff 0 G = 1) {n p : ℕ} (h : ∀ j < n, coeff j F = coeff j G)
    (j : ℕ) (hj : j < n) : coeff j (F ^ p) = coeff j (G ^ p) := by
  have he := coeffLeadingPower F G j p hF hG (fun k hk => h k (by omega))
  rw [h j hj, sub_self, mul_zero, sub_eq_zero] at he
  exact he

private theorem primeIndexPositive (n : ℕ) : 0 < hannaC3Prime n :=
  (Nat.prime_nth_prime _).pos

-- The first n coefficients determine degree n through a linear equation.
private noncomputable def chosenCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      let p := hannaC3Prime (n + 1)
      let earlier := PowerSeries.mk fun j => if _h : j < n + 1 then chosenCoeff j else 0
      coeff n (earlier ^ p) - coeff (n + 1) (earlier ^ p) / (p : ℚ)
termination_by n => n
decreasing_by omega

private noncomputable def chosenSeries : PowerSeries ℚ := PowerSeries.mk chosenCoeff

private theorem chosenSeries_shift : hannaC3Shift chosenSeries := by
  refine ⟨by simp [chosenSeries, chosenCoeff], ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let p := hannaC3Prime (k + 1)
  let earlier : PowerSeries ℚ := PowerSeries.mk fun j => if j < k + 1 then chosenCoeff j else 0
  have h0 : coeff 0 chosenSeries = 1 := by simp [chosenSeries, chosenCoeff]
  have hearlier0 : coeff 0 earlier = 1 := by simp [earlier, chosenCoeff]
  have hagree (j : ℕ) (hj : j < k + 1) : coeff j chosenSeries = coeff j earlier := by
    change coeff j (PowerSeries.mk chosenCoeff) =
      coeff j (PowerSeries.mk fun i => if i < k + 1 then chosenCoeff i else 0)
    rw [coeff_mk, coeff_mk, ite_eq_left hj]
  have hhigh : coeff (k + 1) earlier = 0 := by simp [earlier]
  have hrec : coeff (k + 1) chosenSeries =
      coeff k (earlier ^ p) - coeff (k + 1) (earlier ^ p) / (p : ℚ) := by
    rw [chosenSeries, coeff_mk, chosenCoeff]
    rfl
  have hdiff := coeffLeadingPower chosenSeries earlier (k + 1) p h0 hearlier0 hagree
  have hlow := earlierPowerCoeffs chosenSeries earlier h0 hearlier0 (p := p) hagree k (by omega)
  change coeff (k + 1) (chosenSeries ^ p) = (p : ℚ) * coeff k (chosenSeries ^ p)
  rw [hlow]
  rw [hhigh, sub_zero, hrec] at hdiff
  have hp : (p : ℚ) ≠ 0 := by
    exact_mod_cast (primeIndexPositive (k + 1)).ne'
  field_simp at hdiff
  linear_combination hdiff

private theorem coeffTwoMul (A B : PowerSeries ℚ) :
    coeff 2 (A * B) = coeff 0 A * coeff 2 B + coeff 1 A * coeff 1 B + coeff 2 A * coeff 0 B := by
  rw [coeff_mul]
  change ∑ i ∈ ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)),
    coeff i.1 A * coeff i.2 B = _
  simp [add_assoc]

private theorem coeffThreeMul (A B : PowerSeries ℚ) :
    coeff 3 (A * B) = coeff 0 A * coeff 3 B + coeff 1 A * coeff 2 B +
      coeff 2 A * coeff 1 B + coeff 3 A * coeff 0 B := by
  rw [coeff_mul]
  change ∑ i ∈ ({(0, 3), (1, 2), (2, 1), (3, 0)} : Finset (ℕ × ℕ)),
    coeff i.1 A * coeff i.2 B = _
  simp [add_assoc]

private theorem logDerivativeCoeff (U : PowerSeries ℚ) (hu : hannaC3Shift U) :
    coeff 2 (PowerSeries.derivative U * U⁻¹) = 25 := by
  have hconst : constantCoeff U = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact hu.1
  have h1 : coeff 1 U = 1 := by
    have h := hu.2 1 (by decide)
    norm_num [hannaC3Prime, Nat.nth_prime_zero_eq_two, coeff_one_pow,
      coeff_zero_eq_constantCoeff, hconst] at h
    linarith
  have h2 : coeff 2 U = 2 := by
    have h := hu.2 2 (by decide)
    norm_num [hannaC3Prime, Nat.nth_prime_one_eq_three, pow_succ, coeffTwoMul,
      coeff_one_mul, coeff_zero_eq_constantCoeff, hconst, h1, coeff_one] at h
    linarith
  have h3 : coeff 3 U = 10 := by
    have h := hu.2 3 (by decide)
    norm_num [hannaC3Prime, Nat.nth_prime_two_eq_five, pow_succ, coeffThreeMul,
      coeffTwoMul, coeff_one_mul, coeff_zero_eq_constantCoeff, hconst, h1, h2, coeff_one] at h
    linarith
  have hInv := PowerSeries.mul_inv_cancel U (by rw [hconst]; norm_num)
  have hInv0 : coeff 0 U⁻¹ = 1 := by
    simp [coeff_zero_eq_constantCoeff, hconst]
  have hInv1 : coeff 1 U⁻¹ = -1 := by
    have h := congrArg (coeff 1) hInv
    change coeff 1 (U * U⁻¹) = coeff 1 (1 : PowerSeries ℚ) at h
    rw [coeff_one_mul] at h
    have hinvConst : constantCoeff U⁻¹ = 1 := by simp [hconst]
    norm_num [hconst, hinvConst, h1, coeff_one] at h
    linarith
  have hInv2 : coeff 2 U⁻¹ = -1 := by
    have h := congrArg (coeff 2) hInv
    norm_num [coeffTwoMul, hu.1, h1, h2, hInv0, hInv1, coeff_one] at h
    linarith
  change coeff 2 (PowerSeries.derivative U * U⁻¹) = _
  rw [coeffTwoMul]
  norm_num [coeff_derivative, h1, h2, h3, hInv0, hInv1, hInv2]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨chosenSeries, chosenSeries_shift⟩, ?_⟩
  intro U hU
  have hc := logDerivativeCoeff U hU
  refine ⟨hc, ?_⟩
  intro h
  obtain ⟨z, hz⟩ := h 2 (by decide)
  change coeff 2 (PowerSeries.derivative U * U⁻¹) = _ at hz
  rw [hc] at hz
  norm_num [hannaC3Prime, Nat.nth_prime_one_eq_three] at hz
  have hzCast : ((25 : ℤ) : ℚ) = ((3 * z : ℤ) : ℚ) := by simpa only [Int.cast_mul, Int.cast_ofNat] using hz
  have hzInt : (25 : ℤ) = 3 * z := Int.cast_injective hzCast
  omega
