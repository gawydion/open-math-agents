import OMAStatements.S_oeis_a266461

open OMA.S_oeis_a266461 PowerSeries

private def P (t : ℕ) (x : ℤ) : Bool :=
  if t % 2 = 0 then (if 2 * x = t then true else false) else (if 2 * x = t - 1 then false else true)

private lemma S (t : ℕ) (x : ℤ) : state 27 t x = P t x := by
  induction t generalizing x with
  | zero => simp [state, P]
  | succ t ih => simp only [state, step, ih, P]; push_cast; split_ifs <;> first | rfl | (exfalso; omega)

private lemma V (n : ℕ) : (a n : ℚ) = ∑ i ∈ Finset.range (2 * n + 1), if P n ((n : ℤ) - i) then (2 : ℚ) ^ i else 0 := by
  simp only [a, rowValue, S]; push_cast; exact Finset.sum_congr rfl fun i _ => by cases P n ((n : ℤ) - i) <;> simp

private lemma E (n : ℕ) (h : n % 2 = 0) : (a n : ℚ) = 2 ^ (n / 2) := by
  rw [V, Finset.sum_eq_single (n / 2)]
  · simp only [P, h, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | contradiction | rfl
  · intro i _ hi; simp [P, h, show ¬ (2 * ((n : ℤ) - i) = n) by omega]
  · intro hn; simp at hn; omega

private lemma O (n : ℕ) (h : n % 2 = 1) : (a n : ℚ) = 2 * (4 ^ n - 2 ^ (n / 2)) - 1 := by
  rw [V, Finset.sum_congr rfl (g := fun i => (2 : ℚ) ^ i - if i = n / 2 + 1 then 2 ^ i else 0),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (by simp; omega), geom_sum_eq (by norm_num),
    show (4 : ℚ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num]
  · ring
  · intro i _
    by_cases hi : i = n / 2 + 1
    · subst hi; simp only [P, h, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | simp
    · simp [P, h, hi, show ¬ (2 * ((n : ℤ) - i) = n - 1) by omega]

private lemma R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 19 * a (n - 2) - 50 * a (n - 4) + 32 * a (n - 6) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 6 := ⟨n - 6, by omega⟩
  have h : (a (p + 6) : ℚ) = 19 * a (p + 4) - 50 * a (p + 2) + 32 * a p := by
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · rw [E _ (by omega), E _ (by omega), E _ (by omega), E _ (by omega),
        show (2 * q + 6) / 2 = q + 3 by omega, show (2 * q + 4) / 2 = q + 2 by omega,
        show (2 * q + 2) / 2 = q + 1 by omega, show (2 * q) / 2 = q by omega]; ring
    · rw [O _ (by omega), O _ (by omega), O _ (by omega), O _ (by omega),
        show (2 * q + 1 + 6) / 2 = q + 3 by omega, show (2 * q + 1 + 4) / 2 = q + 2 by omega,
        show (2 * q + 1 + 2) / 2 = q + 1 by omega, show (2 * q + 1) / 2 = q by omega]; ring
  rw [show p + 6 - 2 = p + 4 by omega, show p + 6 - 4 = p + 2 by omega, show p + 6 - 6 = p by omega]
  exact_mod_cast h

theorem OMA.solution : type_of% @OMA.S_oeis_a266461.main := by
  refine ⟨R, ?_, fun n h => by exact_mod_cast O n (Nat.odd_iff.1 h), fun n h => by exact_mod_cast E n (Nat.even_iff.1 h)⟩
  set D : ℚ⟦X⟧ := (1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 2 * X ^ 2)
  have k : A * D = 1 + 5 * X - 17 * X ^ 2 + 28 * X ^ 3 + 16 * X ^ 4 - 48 * X ^ 5 := by
    rw [show A * D = C 1 * A + C (-19) * (A * X ^ 2) + C 50 * (A * X ^ 4) + C (-32) * (A * X ^ 6) by
          simp only [D, map_neg, map_ofNat, map_one]; ring,
      show (1 + 5 * X - 17 * X ^ 2 + 28 * X ^ 3 + 16 * X ^ 4 - 48 * X ^ 5 : ℚ⟦X⟧) =
        C 1 + C 5 * X ^ 1 + C (-17) * X ^ 2 + C 28 * X ^ 3 + C 16 * X ^ 4 + C (-48) * X ^ 5 by
          simp only [map_neg, map_ofNat, map_one]; ring]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, A, coeff_C]
    rcases lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num [E, O]
    · simp (disch := omega) only [if_pos, if_neg]
      have h : (a n : ℚ) = 19 * a (n - 2) - 50 * a (n - 4) + 32 * a (n - 6) := by exact_mod_cast R n hn
      linear_combination h
  rw [← k, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [D]), mul_one]
