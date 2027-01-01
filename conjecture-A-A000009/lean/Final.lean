import Scale
import Kern

namespace A9






theorem ndOK2_pairwise : ∀ L : List ℕ, ndOK2 L = true → L.Pairwise ND := by
  intro L
  induction L with
  | nil => intro; exact List.Pairwise.nil
  | cons x xs ih =>
    intro h
    change (allND x xs && ndOK2 xs) = true at h
    rw [Bool.and_eq_true] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    have h1 := h.1
    clear h ih
    induction xs with
    | nil => simp
    | cons y ys ih2 =>
      change ((Nat.ble 1 (x % y) && Nat.ble 1 (y % x)) && allND x ys) = true at h1
      simp only [Bool.and_eq_true, Nat.ble_eq] at h1
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨fun hd ↦ by have := Nat.mod_eq_zero_of_dvd hd; omega,
          fun hd ↦ by have := Nat.mod_eq_zero_of_dvd hd; omega⟩
      · exact ih2 h1.2 z hz

set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 200







theorem nd_of_blocks : ∀ L : List ℕ,
    (∀ i < L.length, allND (L.getD i 0) (L.drop (i + 1)) = true) → ndOK2 L = true := by
  intro L
  induction L with
  | nil => intro; rfl
  | cons x xs ih =>
    intro h
    change (allND x xs && ndOK2 xs) = true
    rw [Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by simp), ih fun i hi ↦ ?_⟩
    simpa using h (i + 1) (by simp; omega)

theorem ndGo_ok : ∀ (c : ℕ) (l : List ℕ), ndGo c l = true →
    ∀ i < c, i < l.length → allND (l.getD i 0) (l.drop (i + 1)) = true := by
  intro c
  induction c with
  | zero => intro l _ i hi; omega
  | succ c ih =>
    intro l h i hi hil
    cases l with
    | nil => simp at hil
    | cons x xs =>
      change (allND x xs && ndGo c xs) = true at h
      rw [Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := ih xs h.2 i (by omega) (by simp at hil; omega)
        simpa using this

theorem h_nd0 : ndOK2 (tsVals.reverse ++ baseVals) = true := by
  rw [← h_cvl]
  apply nd_of_blocks
  intro i hi
  have hc := List.all_eq_true.1 h_ndcov i (List.mem_range.2 hi)
  obtain ⟨p, hp, hpi⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpi
  have := List.all_eq_true.1 nd_all p hp
  rw [ndBlock] at this
  have h2 := ndGo_ok _ _ this (i - p.1) (by omega) (by simp; omega)
  rw [List.drop_drop, List.getD_eq_getElem?_getD, List.getElem?_drop] at h2
  rw [List.getD_eq_getElem?_getD]
  have e1 : p.1 + (i - p.1) = i := by omega
  have e2 : p.1 + (i - p.1 + 1) = i + 1 := by omega
  rw [e1] at h2
  rwa [e2] at h2

theorem all_lt {l : List ℕ} {n : ℕ} (h : l.all (· < n) = true) : ∀ e ∈ l, e < n := by
  intro e he; simpa using List.all_eq_true.1 h e he

theorem h_check : (Qp * penPos (2 ^ pb) pT pK + penNeg ((2 ^ pb) ^ 2) ((pT + 1) / 2) pK) % (2 ^ pb) ^ pT =
      (Qp * penNeg (2 ^ pb) pT pK + penPos ((2 ^ pb) ^ 2) ((pT + 1) / 2) pK) % (2 ^ pb) ^ pT := by
  have e1 := h_par.2.2.2.2.2.2.2.1
  have e2 := h_par.2.2.2.2.2.2.2.2.1
  have e3 := h_par.2.2.2.2.2.2.2.2.2.1
  have e4 := h_par.2.2.2.2.2.2.2.2.2.2.1
  exact check_conv pb pT pK pk Qp (all_lt e1) (all_lt e2) (all_lt e3) (all_lt e4) h_id0

theorem h_mask : Qp &&& maskD pb ph pk = 0 := by
  have h1 := h_mask0
  rw [withVal_eq] at h1
  rw [chkMask, beq_iff_eq, maskDS_eq] at h1
  exact h1

theorem q_dig : ∀ n < pT, dig (2 ^ pb) Qp n = q n := by
  have hT := h_par.1
  have hK := h_par.2.1
  have hB := h_par.2.2.1
  have hTk := h_par.2.2.2.1
  have hhb := h_par.2.2.2.2.1
  refine digits_eq pb pT pK (2 ^ ph - 1) Qp hK hB (packed_modEq pb pT pK Qp hT hK h_check) ?_
  intro n hn
  have := dig_lt pb ph pk Qp hhb h_mask n (lt_of_lt_of_le hn hTk)
  omega

theorem digS_eq (x n : ℕ) : digS x n = dig (2 ^ pb) x n := by
  rw [digS, dig, Nat.shiftRight_eq_div_pow, pow_mul]

theorem good (m : ℕ) (h : (0 < m && m < pT) = true) :
    ∃ m' : ℕ, 0 < m' ∧ dig (2 ^ pb) Qp m = (Nat.Partition.distincts m').card := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨m, h.1, q_dig m h.2⟩

theorem h_vals : ∀ v ∈ tsVals.reverse ++ baseVals, ∃ m : ℕ, 0 < m ∧ v = (Nat.Partition.distincts m).card := by
  have h1 := h_vals0
  have hTk := h_par.2.2.2.1
  have hidx := h_par.2.2.2.2.2.2.2.2.2.2.2.1
  rw [withVal_eq] at h1
  rw [chkVals, beq_iff_eq] at h1
  intro v hv
  have hv' : v ∈ baseVals ++ tsVals := by
    rw [List.mem_append, List.mem_reverse] at hv
    exact List.mem_append.2 hv.symm
  rw [← h1] at hv'
  have hidx' := List.all_eq_true.1 hidx
  obtain ⟨m, hm, rfl⟩ := getDigs_mem' pb pk Qp _ (fun m hm ↦ by
    have := hidx' m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega) v hv'
  obtain ⟨m', hm', he⟩ := good m (hidx' m hm)
  exact ⟨m', hm', he⟩

theorem small_ok (n : ℕ) (h1 : 0 < n) (h2 : n ≤ 147) :
    ∃ S : List ℕ, S.sum = n ∧ S.Pairwise ND ∧
      ∀ v ∈ S, ∃ m : ℕ, 0 < m ∧ v = (Nat.Partition.distincts m).card := by
  have hs := h_small0
  have hlen := h_par.2.2.2.2.2.1
  have h48 := h_par.2.2.2.2.2.2.1
  have hsm := h_par.2.2.2.2.2.2.2.2.2.2.2.2
  rw [withVal_eq, chkSmall, withVal_eq, List.all_eq_true] at hs
  have := hs (n - 1) (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  have hl : n - 1 < smallIdx.length := by rw [hlen]; omega
  rw [List.getD_eq_getElem _ _ hl] at this
  refine ⟨_, by rw [this.1]; omega, ndOK_pairwise _ this.2, ?_⟩
  intro v hv
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
  have hm' := List.all_eq_true.1 hsm m (List.mem_flatten.2 ⟨_, List.getElem_mem hl, hm⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
  obtain ⟨m', hm'', he⟩ := good m (by simp; omega)
  refine ⟨m', hm'', ?_⟩
  rw [← he, digS, land_mk, low_dig pb 48 m Qp hm'.2, ← digS, digS_eq]

theorem conjA_upto (n : ℕ) (hn : 0 < n) (hHI : n ≤ HI) :
    ∃ k : ℕ, ∃ terms : Fin k → ℕ,
      (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = (Nat.Partition.distincts m).card) ∧
      (∑ i, terms i) = n ∧ (∀ i j, i ≠ j → ¬ terms i ∣ terms j) := by
  by_cases hs : n ≤ 147
  · obtain ⟨S, hS1, hS2, hS3⟩ := small_ok n hn hs
    obtain ⟨k, t, h1, h2, h3⟩ := of_list _ S hS3 hS2
    exact ⟨k, t, h1, by rw [h2, hS1], h3⟩
  · have hr := grow_ok 148 tsVals baseVals 8534 h_grow
      (fun n h1 h2 ↦ base_rep baseVals 148 8387 h_base n h1 (by omega)) n (by omega)
      (by rw [h_HI]; exact hHI)
    obtain ⟨S, hS, hsum⟩ := hr
    have hP : ∀ x ∈ S, ∃ m : ℕ, 0 < m ∧ x = (Nat.Partition.distincts m).card :=
      fun x hx ↦ h_vals x (hS.subset hx)
    obtain ⟨k, t, h1, h2, h3⟩ := of_list _ S hP ((ndOK2_pairwise _ h_nd0).sublist hS)
    exact ⟨k, t, h1, by rw [h2, hsum], h3⟩

#print axioms conjA_upto

end A9
