import OMAStatements.S_oeis_a290197

open OMA.S_oeis_a290197

private def P : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | 1, x, y => decide (2 ≤ x.natAbs + y.natAbs)
  | 2, x, y => !decide (x.natAbs = 1 ∧ y.natAbs = 1)
  | 3, x, y => !decide (x.natAbs ≤ 1 ∧ y.natAbs ≤ 1 ∧ ¬(x = 0 ∧ y = 0))
  | _ + 4, x, y => !decide (x = 0 ∧ y = 0)

private lemma P_far {t : ℕ} (ht : 0 < t) {u v : ℤ} (h : 3 ≤ u.natAbs + v.natAbs) :
    P t u v = true := by
  rcases t with _ | _ | _ | _ | t <;> simp [P] <;> omega

private lemma step (t : ℕ) (x y : ℤ) :
    Nat.testBit 721 ((P t x y).toNat + 2 * ((P t (x - 1) y).toNat + (P t (x + 1) y).toNat +
      (P t x (y - 1)).toNat + (P t x (y + 1)).toNat)) = P (t + 1) x y := by
  by_cases h : x.natAbs + y.natAbs ≤ 3
  · have : -3 ≤ x := by omega
    have : x ≤ 3 := by omega
    have : -3 ≤ y := by omega
    have : y ≤ 3 := by omega
    rcases lt_or_ge t 4 with ht | ht
    · interval_cases t <;> interval_cases x <;> interval_cases y <;> rfl
    · obtain ⟨m, rfl⟩ : ∃ m, t = m + 4 := ⟨t - 4, by omega⟩
      change Nat.testBit 721 _ = P (m + 1 + 4) x y
      dsimp [P]; interval_cases x <;> interval_cases y <;> rfl
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have e : ∀ u v : ℤ, 3 ≤ u.natAbs + v.natAbs → P 0 u v = false := fun _ _ _ =>
        decide_eq_false (by omega)
      rw [e x y (by omega), e (x - 1) y (by omega), e (x + 1) y (by omega),
        e x (y - 1) (by omega), e x (y + 1) (by omega), P_far (by omega) (by omega)]; rfl
    · rw [P_far ht (by omega), P_far ht (by omega), P_far ht (by omega),
        P_far ht (by omega), P_far ht (by omega), P_far (by omega) (by omega)]; rfl

private lemma state_eq (t : ℕ) (x y : ℤ) : state t x y = P t x y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih => simp only [state, ih]; exact step t x y

private lemma geom (n : ℕ) : ∑ k ∈ Finset.range n, (10 : ℚ) ^ k = (10 ^ n - 1) / 9 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a290197.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [← geom]
  have ha : a (m + 4) = ∑ k ∈ Finset.range (m + 4), 10 ^ k := by
    unfold a
    rw [Finset.sum_range_succ', ← Finset.sum_range_reflect (fun k => 10 ^ k)]
    simp [state_eq, P]
    exact Finset.sum_congr rfl fun x _ => by rw [if_neg (by omega)]
  exact_mod_cast ha
