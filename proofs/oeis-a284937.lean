import OMAStatements.S_oeis_a284937

open OMA.S_oeis_a284937

private lemma isucc (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma :=
  Function.iterate_succ_apply' _ _ _

private lemma lf : ∀ u : List ℕ, 2 * u.length ≤ (u.flatMap sigma).length
  | [] => by simp
  | x :: u => by
    have : 2 ≤ (sigma x).length := by rcases x with _ | x <;> simp [sigma]
    rw [List.flatMap_cons, List.length_append, List.length_cons]; have := lf u; omega

private lemma li : ∀ k, k + 1 ≤ (iter k).length
  | 0 => by simp [iter]
  | k + 1 => by rw [isucc]; have := lf (iter k); have := li k; omega

private lemma istep : ∀ k, iter k <+: iter (k + 1)
  | 0 => ⟨[1], by decide⟩
  | k + 1 => by simpa only [isucc] using (istep k).flatMap sigma

private lemma imono {j k} (h : j ≤ k) : iter j <+: iter k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih => exact ih.trans (istep k)

private lemma agree (K i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ (iter K).length) :
    A284935 i = (iter K).getD (i - 1) 0 := by
  have hi := li i
  rw [A284935, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rcases le_total i K with h | h
  · exact (imono h).getElem (by omega)
  · exact ((imono h).getElem (by omega)).symm

private lemma key (u : List ℕ) (L : ℕ) (hL : (u.flatMap sigma).getD L 0 = 1) :
    L + 1 ≤ 2 * ((u.flatMap sigma).take (L + 1)).count 1 ∧
      2 * ((u.flatMap sigma).take (L + 1)).count 1 ≤ L + 3 := by
  induction u generalizing L with
  | nil => simp at hL
  | cons x u ih =>
    rw [List.flatMap_cons] at hL ⊢
    by_cases h : L < (sigma x).length
    · rw [List.getD_append _ _ _ _ h] at hL
      rw [List.take_append_of_le_length (by omega)]
      cases x <;> simp [sigma] at h <;> interval_cases L <;> simp_all [sigma]
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hL
      have hi := ih _ hL
      rw [List.take_append, List.take_of_length_le (by omega), List.count_append,
        show L + 1 - (sigma x).length = L - (sigma x).length + 1 by omega]
      have : (sigma x).length = 2 * (sigma x).count 1 := by cases x <;> simp [sigma]
      omega

private lemma ceq (K m : ℕ) (hm : m ≤ (iter K).length) :
    Nat.count (fun i => 1 ≤ i ∧ A284935 i = 1) (m + 1) = ((iter K).take m).count 1 := by
  induction m with
  | zero => simp [Nat.count_succ]
  | succ m ih =>
    have hlt : m < (iter K).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.count_append, List.count_singleton]
    have hag := agree K (m + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem (iter K) 0 hlt] at hag
    simp [hag]

private lemma ofm : ∀ u : List ℕ, u.length ≤ (u.flatMap sigma).count 1
  | [] => by simp
  | x :: u => by
    have : 1 ≤ (sigma x).count 1 := by cases x <;> simp [sigma]
    have := ofm u; simp; omega

private lemma inf1 : (Set.ofPred (fun i => 1 ≤ i ∧ A284935 i = 1)).Infinite := fun hfin => by
  let k := hfin.toFinset.card
  have hc := Nat.count_le_card hfin ((iter (k + 1)).length + 1)
  rw [ceq _ _ le_rfl, List.take_length, isucc] at hc
  exact Nat.not_succ_le_self k ((li k).trans ((ofm (iter k)).trans hc))

theorem OMA.solution : type_of% @OMA.S_oeis_a284937.main := fun n hn => by
  have hp : 1 ≤ a n ∧ A284935 (a n) = 1 := Nat.nth_mem_of_infinite inf1 (n - 1)
  have hc := Nat.count_nth_succ_of_infinite inf1 (n - 1)
  change Nat.count _ (a n + 1) = n - 1 + 1 at hc
  obtain ⟨m, hm⟩ : ∃ m, a n = m + 1 := ⟨a n - 1, by omega⟩
  rw [hm] at hp hc ⊢
  have hlen := li (m + 1)
  have hw : (iter (m + 1)).getD m 0 = 1 := hp.2
  have hcnt := (ceq (m + 1) (m + 1) (by omega)).symm.trans hc
  rw [isucc] at hw hcnt
  have hk := key (iter m) m hw
  rw [hcnt] at hk; simp; omega
