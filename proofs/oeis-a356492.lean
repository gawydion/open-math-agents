import OMAStatements.S_oeis_a356492

open Matrix OMA.S_oeis_a356492

private lemma four_dvd_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : ∀ c, 2 ∣ A j c - A i c) (hk : ∀ c, 2 ∣ A k c - A i c) : 4 ∣ A.det := by
  choose u hu using hj
  choose w hw using hk
  have h1 : A.det = (A.updateRow j (A j + (-1 : ℤ) • A i)).det :=
    (det_updateRow_add_smul_self A hij.symm (-1)).symm
  have h2 : (A.updateRow j (A j + (-1 : ℤ) • A i)).det =
      ((A.updateRow j (A j + (-1 : ℤ) • A i)).updateRow k (A k + (-1 : ℤ) • A i)).det := by
    have := det_updateRow_add_smul_self (A.updateRow j (A j + (-1 : ℤ) • A i)) hik.symm (-1)
    simpa [updateRow_ne hjk.symm, updateRow_ne hij] using this.symm
  have hB : (A.updateRow j (A j + (-1 : ℤ) • A i)).updateRow k (A k + (-1 : ℤ) • A i) =
      (A.updateRow j ((2 : ℤ) • u)).updateRow k ((2 : ℤ) • w) := by
    congr 1
    · congr 1; ext c; simp; linarith [hu c]
    · ext c; simp; linarith [hw c]
  rw [h1, h2, hB, det_updateRow_smul, updateRow_comm _ hjk, det_updateRow_smul]
  exact ⟨_, by ring⟩

private lemma nth_prime_odd {m : ℕ} (hm : 1 ≤ m) : Nat.nth Nat.Prime m % 2 = 1 := by
  have h2 : 2 < Nat.nth Nat.Prime m := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  exact (Nat.prime_nth_prime m).eq_two_or_odd.resolve_left (by omega)

private lemma four_dvd_of_five_le {n : ℕ} (hn : 5 ≤ n) : 4 ∣ a n := by
  have hodd : ∀ r c : Fin n, 1 ≤ r.1 → r.1 ≤ 3 → toep n r c % 2 = 1 := fun r c hr1 hr3 => by
    have := nth_prime_odd (m := n - 1 - Int.natAbs ((r : ℤ) - c)) (by omega)
    simp only [toep, Matrix.of_apply]; omega
  refine four_dvd_det (toep n) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (by simp) (by simp) (by simp) ?_ ?_ <;> intro c
  · have := hodd ⟨1, by omega⟩ c (by simp) (by simp)
    have := hodd ⟨2, by omega⟩ c (by simp) (by simp); omega
  · have := hodd ⟨1, by omega⟩ c (by simp) (by simp)
    have := hodd ⟨3, by omega⟩ c (by simp) (by simp); omega

theorem OMA.solution : type_of% @OMA.S_oeis_a356492.main := by
  have p0 := Nat.nth_prime_zero_eq_two
  have p1 := Nat.nth_prime_one_eq_three
  have p2 := Nat.nth_prime_two_eq_five
  have p3 := Nat.nth_prime_three_eq_seven
  intro n
  refine ⟨fun ⟨p, hp, hap⟩ => ?_, ?_⟩
  · rcases lt_or_ge n 5 with h5 | h5
    · interval_cases n
      · simp [a] at hap; exact absurd (by exact_mod_cast hap.symm : p = 1) hp.ne_one
      · left; rfl
      · right; rfl
      · have e : toep 3 = !![5, 3, 2; 3, 5, 3; 2, 3, 5] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [toep, p0, p1, p2]
        rw [a, e, show (!![5, 3, 2; 3, 5, 3; 2, 3, 5] : Matrix (Fin 3) (Fin 3) ℤ).det = 51 by decide] at hap
        have : p = 51 := by exact_mod_cast hap.symm
        subst this; norm_num at hp
      · have e : toep 4 = !![7, 5, 3, 2; 5, 7, 5, 3; 3, 5, 7, 5; 2, 3, 5, 7] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [toep, p0, p1, p2, p3]
        rw [a, e, show (!![7, 5, 3, 2; 5, 7, 5, 3; 3, 5, 7, 5; 2, 3, 5, 7] : Matrix (Fin 4) (Fin 4) ℤ).det = 264 by decide] at hap
        have : p = 264 := by exact_mod_cast hap.symm
        subst this; norm_num at hp
    · have h4 : (4 : ℕ) ∣ p := by exact_mod_cast (hap ▸ four_dvd_of_five_le h5)
      have := hp.eq_one_or_self_of_dvd 2 (dvd_trans (by decide) h4)
      have := Nat.le_of_dvd hp.pos h4; omega
  · rintro (rfl | rfl)
    · exact ⟨2, Nat.prime_two, by simp [a, toep, p0]⟩
    · refine ⟨5, by norm_num, ?_⟩
      have e : toep 2 = !![3, 2; 2, 3] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toep, p0, p1]
      rw [a, e, Matrix.det_fin_two_of]; norm_num
