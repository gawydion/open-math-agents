import OMAStatements.S_oeis_a104895

open OMA.S_oeis_a104895

private lemma xb (x y : ℕ) (i j : Bool) :
    (2 * x + i.toNat) ^^^ (2 * y + j.toNat) = 2 * (x ^^^ y) + (bne i j).toNat := by
  rw [← Nat.bit_val, ← Nat.bit_val, ← Nat.bit_val, Nat.xor_bit]

private lemma a_succ {n : ℕ} (hn : n ≠ 0) : a n = if a (n - 2 ^ Nat.log 2 n) < 0 then
    a (n - 2 ^ Nat.log 2 n) + 2 ^ Nat.log 2 n else a (n - 2 ^ Nat.log 2 n) - 2 ^ Nat.log 2 n := by
  rw [a, dif_neg hn]

private lemma a0 : a 0 = 0 := by rw [a]; simp
private lemma a1 : a 1 = -1 := by rw [a_succ one_ne_zero]; simp [a0]

private lemma a_rec (n : ℕ) : a (2 * n) = 2 * a n ∧ a (2 * n + 1) = -2 * a n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a0, a1]
    have hpow := Nat.pow_log_le_self 2 hn.ne'
    have h1 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := Nat.log_two_bit (b := false) hn.ne'
    have h2 : Nat.log 2 (2 * n + 1) = Nat.log 2 n + 1 := Nat.log_two_bit (b := true) hn.ne'
    obtain ⟨e1, e2⟩ := ih (n - 2 ^ Nat.log 2 n) (Nat.sub_lt hn (Nat.two_pow_pos _))
    rw [a_succ hn.ne', a_succ (by omega : 2 * n ≠ 0), a_succ (by omega : 2 * n + 1 ≠ 0), h1, h2,
      show 2 * n - 2 ^ (Nat.log 2 n + 1) = 2 * (n - 2 ^ Nat.log 2 n) by rw [pow_succ]; omega,
      show 2 * n + 1 - 2 ^ (Nat.log 2 n + 1) = 2 * (n - 2 ^ Nat.log 2 n) + 1 by rw [pow_succ]; omega,
      e1, e2]
    simp only [pow_succ]; constructor <;> split_ifs <;> omega

private lemma a_inj : ∀ s x y, x + y ≤ s → a x = a y → x = y
  | 0, x, y, h, _ => by omega
  | s + 1, x, y, hs, hxy => by
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' x <;> obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' y <;>
      simp only [(a_rec n).1, (a_rec n).2, (a_rec m).1, (a_rec m).2] at hxy
    all_goals first | omega | (have := a_inj s n m (by omega) (by omega); omega)

private lemma c_odd (k : ℕ) : c (2 * k + 1) = 2 * b k + 1 := by
  have hv : padicValNat 2 (2 * k + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simpa [c, b, hv] using xb k (2 * k) true false

private lemma c_even {k : ℕ} (hk : 1 ≤ k) : c (2 * k) = 2 * c k := by
  have hv : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
    rw [padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]; ring
  have hle : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd hk pow_padicValNat_dvd
  simp only [c, hv]
  rw [show 2 * k - 2 ^ (padicValNat 2 k + 1) = 2 * (k - 2 ^ padicValNat 2 k) by rw [pow_succ]; omega]
  exact xb k _ false false

private lemma f_eq (k : ℕ) : k ^^^ (2 * k + 1) = c (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [c_odd]; exact xb j (2 * j) false true
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, c_even (by omega), ← ih j (by omega)]
      exact xb j (2 * j + 1) true true

private lemma ab (k : ℕ) : a (b k) = k ∧ (1 ≤ k → a (c k) = -k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [b, a0]
      obtain ⟨i1, i2⟩ := ih j (by omega)
      refine ⟨by rw [show b (2 * j) = 2 * b j from xb j (2 * j) false false, (a_rec _).1, i1]; push_cast; ring,
        fun _ => by rw [c_even hj, (a_rec _).1, i2 hj]; push_cast; ring⟩
    · obtain ⟨i1, -⟩ := ih j (by omega)
      have bo : b (2 * j + 1) = 2 * c (j + 1) + 1 := by simpa [b, f_eq] using xb j (2 * j + 1) true false
      refine ⟨?_, fun _ => by rw [c_odd, (a_rec _).2, i1]; push_cast; ring⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [bo, show c 1 = 1 by simp [c], (a_rec _).2, a1]; norm_num
      · rw [bo, (a_rec _).2, (ih (j + 1) (by omega)).2 (by omega)]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a104895.main :=
  have inj : Function.Injective a := fun _ _ => a_inj _ _ _ le_rfl
  ⟨fun n k => by rw [← (ab k).1]; exact inj.eq_iff,
   fun n k hk => by rw [← (ab k).2 hk]; exact inj.eq_iff⟩
