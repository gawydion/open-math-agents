import OMAStatements.S_oeis_a392666

open OMA.S_oeis_a392666 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392666.main := by
  have hrec : ∀ n k, 1 < k → k < n + 1 →
      T (n + 1) k = (-5 * ((n : ℤ) + 1) + 5 * k + 1) * T n (k - 1) + (-5 * k + 6) * T n k := fun n k h1 h2 => by
    rw [T, if_neg (by omega), if_pos ⟨h1, h2⟩]; ring
  have hp : ∀ m : ℕ, 10 * m ≤ 4 ^ m + 14 := fun m => by
    induction m with
    | zero => decide
    | succ m ih => have := Nat.lt_pow_self (a := 4) (n := m) (by decide); rw [pow_succ]; omega
  have hu : ∀ n, 2 ≤ n → 10 * T n 2 = (-4 : ℤ) ^ n + 14 - 10 * n ∧
      10 * T n (n - 1) = (-4 : ℤ) ^ n + 14 - 10 * n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num [T]
    | succ n hn ih =>
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 : T n 1 = 1 := by simp [hm, T]
      have h2 : T n n = 1 := by simp [hm, T]
      refine ⟨?_, ?_⟩
      · rw [hrec n 2 (by decide) (by omega), h1]; push_cast; linear_combination -4 * ih.1
      · rw [show n + 1 - 1 = n by omega, hrec n n (by omega) (by omega), h2]
        push_cast; linear_combination -4 * ih.2
  have key : ∀ n, (Even n → ∀ k, 1 ≤ k → k ≤ n → 0 ≤ T n k) ∧
      (¬ Even n → ∀ k, 2 ≤ k → k + 1 ≤ n → T n k ≤ 0) := fun n => by
    induction n with
    | zero => exact ⟨fun _ _ _ _ => by omega, fun h => (h ⟨0, rfl⟩).elim⟩
    | succ n ih =>
      refine ⟨fun he k h1 h2 => ?_, fun ho k h1 h2 => ?_⟩
      · have hno : ¬ Even n := fun hn => (Nat.even_add_one.mp he) hn
        have hq : (10 : ℤ) * (n + 1) ≤ 4 ^ (n + 1) + 14 := by exact_mod_cast hp (n + 1)
        rcases (by omega : (k = 1 ∨ k = n + 1) ∨ k = 2 ∨ k = n ∨ (3 ≤ k ∧ k + 1 ≤ n)) with
          (hk | hk) | hk | hk | hk
        · simp [hk, T]
        · simp [hk, T]
        · have h3 := (hu (n + 1) (by omega)).1; rw [Even.neg_pow he] at h3; push_cast at h3; rw [hk]; linarith
        · have h4 := (hu (n + 1) (by omega)).2; rw [Even.neg_pow he] at h4; push_cast at h4; rw [hk]; linarith
        · rw [hrec n k (by omega) (by omega)]
          have := ih.2 hno (k - 1) (by omega) (by omega)
          have := ih.2 hno k (by omega) (by omega)
          nlinarith
      · have hev : Even n := by_contra fun hn => ho (Nat.even_add_one.mpr hn)
        rw [hrec n k (by omega) (by omega)]
        have := ih.1 hev (k - 1) (by omega) (by omega)
        have := ih.1 hev k (by omega) (by omega)
        nlinarith
  exact fun n k he => (key n).1 he k
