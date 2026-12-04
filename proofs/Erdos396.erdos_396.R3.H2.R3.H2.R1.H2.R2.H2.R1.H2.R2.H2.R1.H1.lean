import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1
-- Credit: @akohlgould

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdvd
  set M := (k + 1).factorial
  have hM_ne : M ≠ 0 := Nat.factorial_ne_zero _
  have hp_dvd_M : p ∣ M := hp.dvd_factorial.mpr hpk
  set v := M.factorization p
  have hv_pos : 0 < v := Nat.Prime.factorization_pos_of_dvd hp hM_ne hp_dvd_M
  have hpv_dvd_M : p ^ v ∣ M := Nat.ordProj_dvd M p
  have hpow_dvd_M : p ^ (2 * v) ∣ M ^ 2 := by
    rw [mul_comm, Nat.pow_mul]
    exact Nat.pow_dvd_pow_of_dvd hpv_dvd_M 2
  have hpow_dvd_n1 : p ^ (2 * v) ∣ n + 1 := dvd_trans hpow_dvd_M hdvd
  have hterm : ∀ m ≤ k, (n - m).factorization p = (m + 1).factorization p := by
    intro m hm
    set a := (m + 1).factorization p
    have ha_le_v : a ≤ v := by
      have hd1 : p ^ a ∣ m + 1 := Nat.ordProj_dvd (m + 1) p
      have hd2 : m + 1 ∣ M := Nat.dvd_factorial (Nat.succ_pos m) (by omega)
      exact (hp.pow_dvd_iff_le_factorization hM_ne).mp (dvd_trans hd1 hd2)
    have ha1_le_2v : a + 1 ≤ 2 * v := by omega
    have hpa1_dvd_n1 : p ^ (a + 1) ∣ n + 1 :=
      dvd_trans (Nat.pow_dvd_pow p ha1_le_2v) hpow_dvd_n1
    have hpa_dvd_n1 : p ^ a ∣ n + 1 :=
      dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ a)) hpa1_dvd_n1
    have hpa_dvd_m1 : p ^ a ∣ m + 1 := Nat.ordProj_dvd (m + 1) p
    have hadd : n + 1 = (n - m) + (m + 1) := by omega
    have hpa_dvd_nm : p ^ a ∣ n - m := by
      rw [hadd] at hpa_dvd_n1
      exact (Nat.dvd_add_left hpa_dvd_m1).mp hpa_dvd_n1
    have hle1 : a ≤ (n - m).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hpa_dvd_nm
    have hnot_m1 : ¬ p ^ (a + 1) ∣ m + 1 := by
      intro h
      have := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mp h
      omega
    have hnot_nm : ¬ p ^ (a + 1) ∣ n - m := by
      intro h
      rw [hadd] at hpa1_dvd_n1
      exact hnot_m1 ((Nat.dvd_add_right h).mp hpa1_dvd_n1)
    have hlt : (n - m).factorization p < a + 1 := by
      by_contra hge
      push_neg at hge
      exact hnot_nm (dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd (n - m) p))
    omega
  have hdesc : ∀ m ≤ k + 1,
      (n.descFactorial m).factorization p = m.factorial.factorization p ∧ 0 < n.descFactorial m := by
    intro m hm
    induction m with
    | zero =>
      have h0 : n.descFactorial 0 = 1 := rfl
      rw [h0, Nat.factorial_zero]
      exact ⟨rfl, Nat.one_pos⟩
    | succ m ih =>
      obtain ⟨ih_eq, ih_pos⟩ := ih (by omega)
      have hds : n.descFactorial (m + 1) = (n - m) * n.descFactorial m := rfl
      have hfs : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      have hnm_ne : n - m ≠ 0 := by omega
      have hdm_ne : n.descFactorial m ≠ 0 := ih_pos.ne'
      have hmf_ne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
      rw [hds, hfs, Nat.factorization_mul hnm_ne hdm_ne,
          Nat.factorization_mul (Nat.succ_ne_zero m) hmf_ne]
      simp only [Finsupp.coe_add, Pi.add_apply]
      constructor
      · rw [hterm m (by omega), ih_eq]
      · exact Nat.mul_pos (by omega) ih_pos
  have h_lhs : (n.descFactorial (k + 1)).factorization p = v := (hdesc (k + 1) le_rfl).1
  have h_card : 2 * v ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card := by
    have hsub : Finset.Icc 1 (2 * v) ⊆
        (Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hpr_dvd : p ^ r ∣ n + 1 :=
        dvd_trans (Nat.pow_dvd_pow p hr.2) hpow_dvd_n1
      have hpr_ge2 : 2 ≤ p ^ r := by
        have : p ≤ p ^ r := Nat.le_self_pow (by omega) p
        exact le_trans hp.two_le this
      have hr_lt_pr : r < p ^ r := Nat.lt_pow_self hp.one_lt
      have hpr_le_n1 : p ^ r ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpr_dvd
      refine ⟨⟨hr.1, by omega⟩, ?_⟩
      obtain ⟨q, hq⟩ := hpr_dvd
      rcases q with _ | q
      · simp at hq
      · have hn_eq : n = p ^ r * q + (p ^ r - 1) := by
          have : p ^ r * (q + 1) = p ^ r * q + p ^ r := by ring
          omega
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  omega
