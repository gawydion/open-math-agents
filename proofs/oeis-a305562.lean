import OMAStatements.S_oeis_a305562

open OMA.S_oeis_a305562

private def halfShift : Module.End ℚ (ℕ → ℚ) where
  toFun f i := f (i + 1) / 2
  map_add' f g := funext fun i => add_div _ _ _
  map_smul' r f := funext fun i => by change r * f (i + 1) / 2 = r * (f (i + 1) / 2); ring

private lemma halfShift_pow (k : ℕ) (f : ℕ → ℚ) (s : ℕ) :
    (halfShift ^ k) f s = (1 / 2 : ℚ) ^ k * f (s + k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (halfShift ^ k) f (s + 1) / 2 = _
    rw [ih, pow_succ, show s + 1 + k = s + (k + 1) by omega]; ring

private lemma row_binomial (k s : ℕ) :
    row (s + k) k = ((halfShift + 1) ^ k) (fun n => row n 0) s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [show s + (k + 1) = (s + k) + 1 by omega, row, pow_succ', Module.End.mul_apply,
      show s + k + 1 = (s + 1) + k by omega, ih, ih]; rfl

private lemma diag_rec (n : ℕ) : row (n + 1) 0 =
    ∑ j : Fin (n + 1), (n.choose j.1 : ℚ) * (1 / 2 : ℚ) ^ j.1 * row j.1 0 := by
  have h : row (n + 1) 0 = row (0 + n) n := by simp [row]
  rw [h, row_binomial, (Commute.one_right halfShift).add_pow,
    Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℚ) * (1 / 2 : ℚ) ^ j * row j 0)]
  simp only [one_pow, mul_one, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    Module.End.natCast_apply, halfShift_pow, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, zero_add]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma tri_mono : Monotone tri := monotone_nat_of_le_succ fun n => by simp [tri]

private lemma odd_seq (n : ℕ) : Odd (a n) := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [a, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.choose_self, one_mul, Nat.sub_self, pow_zero,
      mul_one]
    refine Even.add_odd (Finset.even_sum _ fun j _ => ?_) ih
    have hj : tri (j.1 + 1) ≤ tri n := tri_mono j.2
    have hlt : tri (j.1 + 1) < tri (n + 1) := by
      change tri (j.1 + 1) < tri n + n; have := j.2; omega
    exact (even_two.pow_of_ne_zero (Nat.sub_pos_of_lt hlt).ne').mul_left _

private lemma normalized (n : ℕ) : row n 0 = (a n : ℚ) / (2 : ℚ) ^ tri n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [row, a, tri]
    | succ n =>
      rw [diag_rec, a, eq_div_iff (by positivity), Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j.1 j.2, div_pow, one_pow,
        show (2 : ℚ) ^ tri (n + 1) =
            2 ^ (tri (n + 1) - tri (j.1 + 1)) * (2 ^ tri j.1 * 2 ^ j.1) by
          rw [← pow_add, ← pow_add]; congr 1
          exact (Nat.sub_add_cancel (tri_mono (by omega))).symm]
      field_simp

theorem OMA.solution : type_of% @OMA.S_oeis_a305562.main := by
  rintro (_ | n) hn
  · omega
  · change (a (n + 1) : ℤ) = (row n n).num
    rw [show row n n = row (n + 1) 0 by rw [row], normalized]
    have hcop : Nat.Coprime (a (n + 1)) (2 ^ tri (n + 1)) :=
      (odd_seq (n + 1)).coprime_two_right.pow_right _
    simpa using (Rat.num_div_eq_of_coprime (a := (a (n + 1) : ℤ))
      (b := ((2 ^ tri (n + 1) : ℕ) : ℤ)) (by positivity) (by simpa using hcop)).symm
