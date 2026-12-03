import OMAStatements.S_oeis_a074356

open OMA.S_oeis_a074356 PowerSeries
open scoped PowerSeries

private noncomputable def c (j n : ℕ) : ℤ := (nu 1 3 n).coeff j
private noncomputable def S (j : ℕ) : ℤ⟦X⟧ := mk (c j)
private noncomputable def D : ℤ⟦X⟧ := 1 - X - C 3 * X ^ 2

private lemma step (j n : ℕ) (hn : j ≤ n) :
    c j (n + 2) = c j (n + 1) + 3 * ∑ i ∈ Finset.range (j + 1), c (j - i) n := by
  change (Polynomial.C 1 * nu 1 3 (n + 1) +
    Polynomial.C 3 * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * nu 1 3 n).coeff j = _
  rw [mul_assoc (Polynomial.C 3), Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  change 1 * c j (n + 1) + 3 * _ = _
  rw [one_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 2; refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn
  simp [hi', c]

private lemma d_mul (f : ℤ⟦X⟧) (n : ℕ) :
    coeff (n + 2) (D * f) = coeff (n + 2) f - coeff (n + 1) f - 3 * coeff n f := by
  simp only [D, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul]

private lemma cX (f : ℤ⟦X⟧) (n : ℕ) : coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  simpa using coeff_X_pow_mul' f 1 n

private lemma cI (z : ℤ) (n : ℕ) : (z : Polynomial ℤ).coeff n = if n = 0 then z else 0 :=
  Polynomial.coeff_C

private lemma ids :
    D * S 0 = 1 ∧ D * S 1 = C 3 * (X ^ 2 * (S 0 - 1)) ∧
    D * S 2 = C 3 * (X ^ 2 * (S 1 + S 0 - 1 - X)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext n
    by_cases h : n < 4
    · interval_cases n <;>
        simp only [D, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, cX,
          coeff_X_pow_mul', coeff_one, S, coeff_mk, coeff_X] <;>
        norm_num [c, nu, Polynomial.coeff_one, cI, Polynomial.coeff_X, Polynomial.coeff_X_pow,
          Polynomial.coeff_mul, Finset.sum_range_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    · obtain ⟨k, rfl⟩ : ∃ k, n = (k + 2) + 2 := ⟨n - 4, by omega⟩
      simp (disch := omega) only [if_neg, d_mul, coeff_C_mul, coeff_X_pow_mul, map_add, map_sub, S,
        coeff_mk, coeff_one, coeff_X]
      first
        | (have hs := step 0 (k + 2) (by omega); simp at hs; linear_combination hs)
        | (have hs := step 1 (k + 2) (by omega); norm_num [Finset.sum_range_succ] at hs; linear_combination hs)
        | (have hs := step 2 (k + 2) (by omega); norm_num [Finset.sum_range_succ] at hs; linear_combination hs)

private lemma gf : (1 - X - 3 * X ^ 2 : ℤ⟦X⟧) ^ 3 * mk a = 3 * X ^ 4 * (2 - 3 * X) * (2 + 4 * X + 3 * X ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := ids
  have h01 : D ^ 2 * S 1 = C 3 * X ^ 2 * (1 - D) := by linear_combination D * h1 + C 3 * X ^ 2 * h0
  have h2' : D ^ 3 * S 2 = C 3 * X ^ 2 * (C 3 * X ^ 2 * (1 - D) + D - D ^ 2 * (1 + X)) := by
    linear_combination D ^ 2 * h2 + C 3 * X ^ 2 * h01 + (C 3 * X ^ 2 * D) * h0
  change (1 - X - 3 * X ^ 2 : ℤ⟦X⟧) ^ 3 * S 2 = _
  have hd : D = (1 - X - 3 * X ^ 2 : ℤ⟦X⟧) := by simp [D]
  rw [← hd, h2', hd]; norm_num; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a074356.main := by
  refine ⟨gf, fun n hn => ?_⟩
  have hDen : (1 - X - 3 * X ^ 2 : ℤ⟦X⟧) ^ 3 =
      1 - C 3 * X ^ 1 - C 6 * X ^ 2 + C 17 * X ^ 3 + C 18 * X ^ 4 - C 27 * X ^ 5 - C 27 * X ^ 6 := by
    norm_num; ring
  have hNum : (3 * X ^ 4 * (2 - 3 * X) * (2 + 4 * X + 3 * X ^ 2) : ℤ⟦X⟧) =
      C 12 * X ^ 4 + C 6 * X ^ 5 - C 18 * X ^ 6 - C 27 * X ^ 7 := by norm_num; ring
  have h := congrArg (coeff n) (hDen ▸ hNum ▸ gf)
  simp (disch := omega) only [if_pos, if_neg, sub_mul, add_mul, one_mul, mul_assoc, map_sub,
    map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at h
  omega
