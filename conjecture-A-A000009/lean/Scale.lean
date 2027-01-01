import A9

namespace A9


theorem withVal_eq {α : Type} (x : ℕ) (f : ℕ → α) : withVal x f = f x := by
  cases x <;> rfl


theorem land_mk (x n : ℕ) : x &&& mk n = x % 2 ^ n := by
  rw [mk, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

/-! ### Sums of powers by a balanced tree -/


theorem treeSum_eq (b : ℕ) : ∀ d (es : List ℕ), (∀ e ∈ es, e < 2 ^ d) →
    treeSum b d es = (es.map fun e ↦ 2 ^ (b * e)).sum := by
  intro d
  induction d with
  | zero =>
    intro es hes
    simp only [treeSum]
    have : es.map (fun e ↦ 2 ^ (b * e)) = es.map (fun _ ↦ 1) := by
      apply List.map_congr_left
      intro e he
      have h0 : e = 0 := by have := hes e he; rw [pow_zero] at this; omega
      simp [h0]
    rw [this]; simp
  | succ d ih =>
    intro es hes
    cases es with
    | nil => simp [treeSum]
    | cons e0 es0 =>
      rw [treeSum]
      set es := e0 :: es0
      rw [ih _ (fun e he ↦ (List.mem_filter.1 he |>.2 |> of_decide_eq_true)),
        ih _ (by
          intro e he
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
          have h1 := hes e' (List.mem_filter.1 he').1
          have h2 := of_decide_eq_true (List.mem_filter.1 he').2
          rw [pow_succ] at h1
          omega)]
      rw [Nat.shiftLeft_eq, List.map_map, ← List.sum_map_mul_right]
      have hp := (List.filter_append_perm (fun e ↦ decide (e < 2 ^ d)) es).map
        (fun e ↦ 2 ^ (b * e))
      rw [← hp.sum_eq, List.map_append, List.sum_append]
      congr 1
      congr 1
      have hf : (fun e ↦ decide ¬ e < 2 ^ d) = (fun x ↦ !decide (x < 2 ^ d)) := by
        funext x; by_cases hx : x < 2 ^ d <;> simp [hx]
      rw [hf]
      apply List.map_congr_left
      intro e he
      have h2 : ¬ e < 2 ^ d := by simpa using (List.mem_filter.1 he).2
      simp only [Function.comp]
      rw [← pow_add, ← Nat.mul_add]
      congr 2
      omega

/-! ### Digit extraction by a balanced tree -/

theorem low_dig (b N m x : ℕ) (hm : m < N) :
    ((x % 2 ^ (b * N)) >>> (b * m)) % 2 ^ b = (x >>> (b * m)) % 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < b
  · have : b * m + i < b * N := by
      have : b * (m + 1) ≤ b * N := Nat.mul_le_mul_left _ hm
      rw [Nat.mul_succ] at this; omega
    simp [hi, this]
  · simp [hi]


theorem getDigs_mem (b : ℕ) : ∀ d x (ms : List ℕ), (∀ m ∈ ms, m < 2 ^ d) →
    ∀ v ∈ getDigs b d x ms, ∃ m ∈ ms, v = (x >>> (b * m)) % 2 ^ b := by
  intro d
  induction d with
  | zero =>
    intro x ms hms v hv
    simp only [getDigs, List.mem_map] at hv
    obtain ⟨m, hm, rfl⟩ := hv
    have : m = 0 := by have := hms m hm; simpa using this
    exact ⟨m, hm, by simp [this]⟩
  | succ d ih =>
    intro x ms hms v hv
    cases ms with
    | nil => simp [getDigs] at hv
    | cons m0 ms0 =>
      rw [getDigs] at hv
      simp only [withVal_eq, List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨m, hm, rfl⟩ := ih _ _ (fun e he ↦ (List.mem_filter.1 he |>.2 |> of_decide_eq_true))
          v hv
        refine ⟨m, (List.mem_filter.1 hm).1, ?_⟩
        rw [land_mk, low_dig b (2 ^ d) m x (of_decide_eq_true (List.mem_filter.1 hm).2)]
      · obtain ⟨m', hm', rfl⟩ := ih _ _ (by
          intro e he
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
          have h1 := hms e' (List.mem_filter.1 he').1
          have h2 := of_decide_eq_true (List.mem_filter.1 he').2
          rw [pow_succ] at h1
          omega) v hv
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
        refine ⟨m, (List.mem_filter.1 hm).1, ?_⟩
        have h2 : ¬ m < 2 ^ d := by simpa using (List.mem_filter.1 hm).2
        rw [← Nat.shiftRight_add, ← Nat.mul_add]
        congr 3
        omega

theorem getDigs_mem' (b d x : ℕ) (ms : List ℕ) (hms : ∀ m ∈ ms, m < 2 ^ d) :
    ∀ v ∈ getDigs b d x ms, ∃ m ∈ ms, v = dig (2 ^ b) x m := by
  intro v hv
  obtain ⟨m, hm, rfl⟩ := getDigs_mem b d x ms hms v hv
  exact ⟨m, hm, by rw [dig, Nat.shiftRight_eq_div_pow, pow_mul]⟩

/-! ### Pentagonal exponent lists -/



theorem flat_sum (c U K r : ℕ) :
    (((List.range K).flatMap fun j ↦ if (j + 1) % 2 = r then
      (if gp (j + 1) < U then [gp (j + 1)] else []) ++ (if gm (j + 1) < U then [gm (j + 1)] else [])
      else []).map (c ^ ·)).sum =
    ((List.range K).map fun j ↦ if (j + 1) % 2 = r then contrib c U j else 0).sum := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      List.map_append, List.sum_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, contrib]
    by_cases h1 : (K + 1) % 2 = r <;> by_cases h2 : gp (K + 1) < U <;>
      by_cases h3 : gm (K + 1) < U <;> simp [h1, h2, h3]

theorem expsPos_sum (c U K : ℕ) : ((expsPos U K).map (c ^ ·)).sum = penPos c U K := by
  rw [expsPos, List.map_cons, List.sum_cons, flat_sum, penPos, pow_zero]

theorem expsNeg_sum (c U K : ℕ) : ((expsNeg U K).map (c ^ ·)).sum = penNeg c U K := by
  rw [expsNeg, flat_sum, penNeg]

theorem penPos_tree (s U K d : ℕ) (h : ∀ e ∈ expsPos U K, e < 2 ^ d) :
    penPos (2 ^ s) U K = treeSum s d (expsPos U K) := by
  rw [treeSum_eq s d _ h, ← expsPos_sum]
  simp only [← pow_mul]

theorem penNeg_tree (s U K d : ℕ) (h : ∀ e ∈ expsNeg U K, e < 2 ^ d) :
    penNeg (2 ^ s) U K = treeSum s d (expsNeg U K) := by
  rw [treeSum_eq s d _ h, ← expsNeg_sum]
  simp only [← pow_mul]

theorem check_conv (b T K d Qp : ℕ) (e1 : ∀ e ∈ expsPos T K, e < 2 ^ d)
    (e2 : ∀ e ∈ expsNeg T K, e < 2 ^ d) (e3 : ∀ e ∈ expsPos ((T + 1) / 2) K, e < 2 ^ d)
    (e4 : ∀ e ∈ expsNeg ((T + 1) / 2) K, e < 2 ^ d)
    (h : (Qp * treeSum b d (expsPos T K) + treeSum (2 * b) d (expsNeg ((T + 1) / 2) K)) &&& mk (b * T) =
      (Qp * treeSum b d (expsNeg T K) + treeSum (2 * b) d (expsPos ((T + 1) / 2) K)) &&& mk (b * T)) :
    (Qp * penPos (2 ^ b) T K + penNeg ((2 ^ b) ^ 2) ((T + 1) / 2) K) % (2 ^ b) ^ T =
      (Qp * penNeg (2 ^ b) T K + penPos ((2 ^ b) ^ 2) ((T + 1) / 2) K) % (2 ^ b) ^ T := by
  rw [land_mk, land_mk] at h
  rw [← pow_mul, penPos_tree b _ _ d e1, penNeg_tree b _ _ d e2,
    penPos_tree (b * 2) _ _ d e3, penNeg_tree (b * 2) _ _ d e4, ← pow_mul, mul_comm b 2]
  exact h

/-! ### Forced Newton iteration and doubling mask -/




theorem maskDS_eq (b h : ℕ) : ∀ k, maskDS b h k = maskD b h k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [maskDS, withVal_eq, ih, maskD]

end A9
