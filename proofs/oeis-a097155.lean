import OMAStatements.S_oeis_a097155

open OMA.S_oeis_a097155

private lemma eqZero : ∀ L, Nat.ofDigits 10 L = 0 → ∀ d ∈ L, d = 0
  | [], _, _, h => nomatch h
  | hd :: t, h, d, hdm => by
    rw [Nat.ofDigits_cons] at h
    rcases List.mem_cons.mp hdm with rfl | hdm
    · omega
    · exact eqZero t (by omega) d hdm

private lemma zeros : ∀ L, (∀ d ∈ L, d = 0) → Nat.ofDigits 10 L = 0
  | [], _ => rfl
  | hd :: t, h => by rw [Nat.ofDigits_cons, h hd (by simp), zeros t fun d hd => h d (by simp [hd])]

theorem OMA.solution : type_of% @OMA.S_oeis_a097155.main := by
  intro x
  refine ⟨fun hfx => ?_, fun h => by rcases h with rfl | rfl <;> decide⟩
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · exact Or.inl rfl
  right
  unfold f at hfx
  set L := Nat.digits 10 x with hL
  have hdig : ∀ d ∈ L, d < 10 := fun d hd => Nat.digits_lt_base (by decide) hd
  have hm9 : maxDigit x ≤ 9 := List.max_le_of_forall_le L 9 fun d hd => Nat.le_of_lt_succ (hdig d hd)
  have hrev : rev x = x + maxDigit x := by omega
  have hmod : rev x % 9 = x % 9 := by
    have odm : ∀ M, Nat.ofDigits 10 M % 9 = M.sum % 9 := fun M => by
      simpa [Nat.ofDigits_one] using Nat.ofDigits_mod 10 9 M
    unfold rev; rw [odm, List.sum_reverse, ← odm, Nat.ofDigits_digits]
  have hmpos : 1 ≤ maxDigit x := List.le_max_of_le' 0
    (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)))
    (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 (by omega)))
  have hm : maxDigit x = 9 := by rw [hrev] at hmod; omega
  rw [hm] at hrev
  have hx10 : 10 ≤ x := by
    by_contra hlt
    have : rev x = x := by
      unfold rev; rw [Nat.digits_of_lt 10 x (by omega) (by omega)]; simp
    omega
  have hLc : L = (x % 10) :: Nat.digits 10 (x / 10) := by rw [hL]; exact Nat.digits_def' (by decide) hxpos
  obtain ⟨mid, a, hmid⟩ := (List.eq_nil_or_concat (Nat.digits 10 (x / 10))).resolve_left
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  set d0 := x % 10
  have hLf : L = d0 :: (mid ++ [a]) := by rw [hLc, hmid, List.concat_eq_append]
  have ha : a < 10 := hdig a (by rw [hLf]; simp)
  have hd0lt : d0 < 10 := Nat.mod_lt _ (by decide)
  have hmidd : ∀ d ∈ mid, d < 10 := fun d hd => hdig d (by rw [hLf]; simp [hd])
  set M := Nat.ofDigits 10 mid
  set M' := Nat.ofDigits 10 mid.reverse
  set Q := 10 ^ mid.length
  have hMlt : M < Q := Nat.ofDigits_lt_base_pow_length (by decide) hmidd
  have hM'lt : M' < Q := by
    rw [show Q = 10 ^ mid.reverse.length by simp [Q]]
    exact Nat.ofDigits_lt_base_pow_length (by decide) fun d hd => hmidd d (List.mem_reverse.mp hd)
  have hxe : x = d0 + 10 * (M + Q * a) := by
    have := Nat.ofDigits_digits 10 x
    rw [← hL, hLf, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton] at this
    exact this.symm
  have hre : rev x = a + 10 * (M' + Q * d0) := by
    unfold rev
    rw [← hL, hLf, List.reverse_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_append,
      Nat.ofDigits_singleton, List.length_reverse]
  rw [hre, hxe] at hrev
  rcases (by omega : d0 = a + 1 ∨ (d0 = 0 ∧ a = 9)) with hc | ⟨hc1, hc2⟩
  · have hQa : Q * d0 = Q * a + Q := by rw [hc]; ring
    have hM0 : M = 0 := zeros mid fun d hd => eqZero mid.reverse (by omega) d (List.mem_reverse.mpr hd)
    have hQ1 : Q = 1 := by omega
    have hmidnil : mid = [] := List.eq_nil_of_length_eq_zero <| by
      by_contra hne
      have : 10 ^ 1 ≤ 10 ^ mid.length := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hmax : maxDigit x = max d0 (max a 0) := by unfold maxDigit; rw [← hL, hLf, hmidnil]; rfl
    rw [hm] at hmax; rw [hQ1, hM0] at hxe; omega
  · rw [hc1, hc2] at hrev; omega
