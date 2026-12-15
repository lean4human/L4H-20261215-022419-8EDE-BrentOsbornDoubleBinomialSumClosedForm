import Target

open scoped BigOperators
open Finset

private noncomputable def boWeight (n : ℕ) (k : ℤ) : ℚ :=
  brentOsbornBinomial (2 * n) (n + k)

private theorem boWeight_ofNat (n k : ℕ) :
    boWeight n k = ((2 * n).choose (n + k) : ℚ) := by
  have h : 0 ≤ (n : ℤ) + k := by omega
  simp [boWeight, brentOsbornBinomial, Int.toNat_add, h]

private theorem boWeight_even (n : ℕ) (k : ℤ) : boWeight n (-k) = boWeight n k := by
  unfold boWeight brentOsbornBinomial
  by_cases hl : 0 ≤ (n : ℤ) + -k <;> by_cases hr : 0 ≤ (n : ℤ) + k
  · rw [ite_eq_left hl, ite_eq_left hr]
    congr 1
    exact Nat.choose_symm_of_eq_add (by omega)
  · rw [ite_eq_left hl, ite_eq_right hr, Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  · rw [ite_eq_right hl, ite_eq_left hr, Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  · omega

private theorem boFold (f : ℤ → ℚ) (even : ∀ i, f (-i) = f i) (n : ℕ) :
    ∑ i ∈ Icc (-(n : ℤ)) n, f i = f 0 + 2 * ∑ i ∈ range n, f ((i : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have interval : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Icc (-(n : ℤ)) n)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [interval, sum_insert, sum_insert, even, ih, sum_range_succ]
    · push_cast
      ring
    · simp
    · simp
      omega

private noncomputable def boFlux (n p : ℕ) : ℚ := ((n : ℚ) + p) * boWeight n p

private theorem boFlux_succ (n p : ℕ) (h : p ≤ n) :
    boFlux n (p + 1) = ((n : ℚ) - p) * boWeight n p := by
  unfold boFlux
  simp_rw [boWeight_ofNat]
  have hn : 2 * n - (n + p) = n - p := by omega
  have recurrence := Nat.choose_succ_right_eq (2 * n) (n + p)
  rw [hn] at recurrence
  have hcast := congrArg (fun a : ℕ => (a : ℚ)) recurrence
  push_cast [Nat.cast_sub h] at hcast ⊢
  linear_combination hcast

private theorem boFlux_boundary (n : ℕ) : boFlux n (n + 1) = 0 := by
  rw [boFlux_succ n n le_rfl]
  ring

private theorem boFlux_moment (n : ℕ) :
    2 * (∑ p ∈ range (n + 1), (p : ℚ) * boWeight n p) = boFlux n 0 := by
  rw [mul_sum]
  have term : ∀ p ∈ range (n + 1), 2 * ((p : ℚ) * boWeight n p) = boFlux n p - boFlux n (p + 1) := by
    intro p hp
    rw [boFlux_succ n p (by simpa using hp), boFlux]
    ring
  rw [sum_congr rfl term, sum_range_sub', boFlux_boundary, sub_zero]

private theorem boFlux_pair (n p q : ℕ) (hp : p ≤ n) (hq : q ≤ n) :
    (2 * (n : ℚ)) * (boWeight n p * boWeight n q * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2)) =
      ((p : ℚ) - q) * (boFlux n p * boFlux n q - boFlux n (p + 1) * boFlux n (q + 1)) := by
  rw [boFlux_succ n p hp, boFlux_succ n q hq, boFlux, boFlux]
  ring

private theorem boHalfSquare (f : ℕ → ℕ → ℚ) (symmetric : ∀ p q, f p q = f q p)
    (diagonal : ∀ p, f p p = 0) (m : ℕ) :
    ∑ p ∈ range m, ∑ q ∈ range m, f p q = 2 * ∑ p ∈ range m, ∑ q ∈ range p, f p q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun p => ∑ q ∈ range (m + 1), f p q),
      sum_range_succ (fun p => ∑ q ∈ range p, f p q)]
    simp_rw [sum_range_succ (f _), sum_add_distrib, diagonal, add_zero]
    rw [ih, sum_congr rfl (fun p _ => symmetric p m)]
    ring

private theorem boShiftTriangle (b : ℕ → ℚ) (m : ℕ) (boundary : b m = 0) :
    ∑ p ∈ range m, ∑ q ∈ range p,
      ((p : ℚ) - q) * (b p * b q - b (p + 1) * b (q + 1)) =
      ∑ p ∈ range m, (p : ℚ) * b p * b 0 := by
  let H (p q : ℕ) := ((p : ℚ) - q) * (b p * b q)
  let row (p : ℕ) := ∑ q ∈ range p, H p q
  have moved (p : ℕ) : ∑ q ∈ range p, H (p + 1) (q + 1) =
      row (p + 1) - H (p + 1) 0 := by
    rw [show row (p + 1) = _ from sum_range_succ' (H (p + 1)) p]
    ring
  have each (p : ℕ) :
      (∑ q ∈ range p, ((p : ℚ) - q) * (b p * b q - b (p + 1) * b (q + 1))) =
        row p - row (p + 1) + H (p + 1) 0 := by
    have term : ∀ q ∈ range p,
        ((p : ℚ) - q) * (b p * b q - b (p + 1) * b (q + 1)) = H p q - H (p + 1) (q + 1) := by
      intro q _
      unfold H
      push_cast
      ring
    rw [sum_congr rfl term, sum_sub_distrib, moved, ← show row p = _ from rfl]
    ring
  have zeroRow : row 0 = 0 := by simp [row]
  have lastRow : row m = 0 := by simp [row, H, boundary]
  rw [sum_congr rfl (fun p _ => each p), sum_add_distrib, sum_range_sub', zeroRow, lastRow,
    sub_self, zero_add]
  have boundaryTerm : H m 0 = 0 := by simp [H, boundary]
  have initialTerm : H 0 0 = 0 := by simp [H]
  have shift : (∑ p ∈ range m, H (p + 1) 0) = ∑ p ∈ range m, H p 0 := by
    have a := sum_range_succ' (fun p => H p 0) m
    have b := sum_range_succ (fun p => H p 0) m
    rw [initialTerm, add_zero] at a
    rw [boundaryTerm, add_zero] at b
    exact a.symm.trans b
  rw [shift]
  apply sum_congr rfl
  intro p _
  simp [H, mul_assoc]

private noncomputable def boKernel (n : ℕ) (p q : ℤ) : ℚ :=
  boWeight n p * boWeight n q * |(p : ℚ) ^ 2 - (q : ℚ) ^ 2|

private theorem boKernel_symm (n : ℕ) (p q : ℤ) : boKernel n p q = boKernel n q p := by
  unfold boKernel
  rw [abs_sub_comm, mul_comm (boWeight n p)]

private theorem boKernel_even (n : ℕ) (p q : ℤ) : boKernel n (-p) q = boKernel n p q := by
  simp [boKernel, boWeight_even]

private theorem boKernel_diag (n : ℕ) (p : ℤ) : boKernel n p p = 0 := by
  simp [boKernel]

private theorem boKernel_even_right (n : ℕ) (p q : ℤ) : boKernel n p (-q) = boKernel n p q := by
  rw [boKernel_symm n p (-q), boKernel_even, boKernel_symm n q p]

private theorem boKernel_plain (n p q : ℕ) (h : q ≤ p) :
    boKernel n p q = boWeight n p * boWeight n q * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) := by
  have hpq : (q : ℚ) ≤ p := by exact_mod_cast h
  have sign : 0 ≤ (p : ℚ) ^ 2 - (q : ℚ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (by positivity : 0 ≤ (p : ℚ) + q)]
  simp [boKernel, abs_of_nonneg sign]

private theorem boFoldSquare (n : ℕ) :
    brentOsbornDoubleSum n =
      4 * (∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), boKernel n p q) -
      4 * ∑ p ∈ range (n + 1), boKernel n p 0 := by
  let g (p q : ℕ) := boKernel n p q
  have foldInner (p : ℤ) : ∑ q ∈ Icc (-(n : ℤ)) n, boKernel n p q =
      boKernel n p 0 + 2 * ∑ q ∈ range n, boKernel n p ((q : ℤ) + 1) :=
    boFold _ (boKernel_even_right n p) n
  have foldOuter : ∑ p ∈ Icc (-(n : ℤ)) n, ∑ q ∈ Icc (-(n : ℤ)) n, boKernel n p q =
      (∑ q ∈ Icc (-(n : ℤ)) n, boKernel n 0 q) +
      2 * ∑ p ∈ range n, ∑ q ∈ Icc (-(n : ℤ)) n, boKernel n ((p : ℤ) + 1) q :=
    boFold _ (fun p => sum_congr rfl fun q _ => boKernel_even n p q) n
  change (∑ p ∈ Icc (-(n : ℤ)) n, ∑ q ∈ Icc (-(n : ℤ)) n, boKernel n p q) =
    4 * (∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), g p q) -
    4 * ∑ p ∈ range (n + 1), g p 0
  rw [foldOuter]
  simp_rw [foldInner]
  have casts (p : ℕ) : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
  simp_rw [casts, ← show ∀ p q : ℕ, g p q = boKernel n p q from fun _ _ => rfl]
  simp_rw [sum_range_succ' (g _), sum_range_succ' (fun p => _), sum_add_distrib, ← mul_sum]
  simp only [g, Nat.cast_zero, boKernel_diag, zero_add]
  simp_rw [boKernel_symm n 0]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num [brentOsbornDoubleSum]
  let a0 := boWeight n 0
  let M1 := ∑ p ∈ range (n + 1), (p : ℚ) * boWeight n p
  let M2 := ∑ p ∈ range (n + 1), (p : ℚ) ^ 2 * boWeight n p
  let tri := ∑ p ∈ range (n + 1), ∑ q ∈ range p, boKernel n p q
  have fluxSum : (∑ p ∈ range (n + 1), (p : ℚ) * boFlux n p * boFlux n 0) =
      (n : ℚ) * (a0 * ((n : ℚ) * M1 + M2)) := by
    unfold M1 M2
    simp_rw [mul_add, mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp [boFlux, a0]
    ring
  have cancel : (2 * (n : ℚ)) * tri = (n : ℚ) * (a0 * ((n : ℚ) * M1 + M2)) := by
    unfold tri
    simp_rw [mul_sum]
    calc
      _ = ∑ p ∈ range (n + 1), ∑ q ∈ range p,
        ((p : ℚ) - q) * (boFlux n p * boFlux n q - boFlux n (p + 1) * boFlux n (q + 1)) := by
          apply sum_congr rfl
          intro p hp
          apply sum_congr rfl
          intro q hq
          have hp' : p ≤ n := by simpa using hp
          have hq' : q < p := mem_range.mp hq
          rw [boKernel_plain n p q hq'.le, boFlux_pair n p q hp' (hq'.le.trans hp')]
      _ = _ := (boShiftTriangle (boFlux n) (n + 1) (boFlux_boundary n)).trans fluxSum
  have triEq : 2 * tri = a0 * ((n : ℚ) * M1 + M2) := by
    apply mul_left_cancel₀ (a := (n : ℚ)) (by exact_mod_cast hn)
    convert cancel using 1
    ring
  have moment : 2 * M1 = (n : ℚ) * a0 := by
    simpa [M1, a0, boFlux] using boFlux_moment n
  have axis : (∑ p ∈ range (n + 1), boKernel n p 0) = a0 * M2 := by
    unfold M2
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    change boKernel n p ((0 : ℕ) : ℤ) = _
    rw [boKernel_plain n p 0 (Nat.zero_le _)]
    simp only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    unfold a0
    ring
  rw [boFoldSquare, boHalfSquare (fun p q : ℕ => boKernel n p q)
    (fun p q => boKernel_symm n p q) (fun p => boKernel_diag n p), axis]
  change 4 * (2 * tri) - 4 * (a0 * M2) = _
  rw [triEq]
  have a0Eq : a0 = ((2 * n).choose n : ℚ) := by
    simpa [a0] using boWeight_ofNat n 0
  rw [← a0Eq]
  linear_combination (2 * (n : ℚ) * a0) * moment
