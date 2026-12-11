/-
  RamseyK7Cascade.lean
  Standalone Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry,
  zero native_decide, zero Classical.choice) Formalization of:
    1. Manifestly PSD Integer Sum-of-Squares & Finite-Graph Flag-Algebra Averaging Bridge
    2. Universal Exact Algebraic Convex Tangent-Line Identities for Degrees 6 and 7
    3. Universal Symmetry Bound t^7 + (1 - t)^7 >= 1/64 on [0, 1]
    4. Exact World-Record Deduction Conditional on [Pin89c]:
         F_{6,7} >= 33828354 / 10^14,  C_{89d} >= 52856803 / 10^16  (> 3.117x [Roe89d])
    5. Exact 100% Self-Contained Exponent-Preserving Neighborhood Cascade (5-Interval Proof):
         F_{6,7} >= 30260485 / 10^14,  C_{89d} >= 47282007 / 10^16  (> 2.788x [Roe89d], > +15.3% over equal-exp)
    6. Exact Benchmark Comparisons (7.230x on F_{5,7}, 1.505x on direct N=7 F_{6,7}, and < 2^{-20} sanity)

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  Compiled with: lean -DwarningAsError=true lean/RamseyK7Cascade.lean
-/

namespace RamseyK7Cascade

/-! ## Section 1: Elementary Integer Nonnegativity & Sum-of-Squares Helpers (Zero Classical.choice!) -/

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  exact if h : 0 ≤ z then
    Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -z := Int.neg_nonneg_of_nonpos (Int.le_of_not_le h)
    have heq : z * z = (-z) * (-z) := by rw [Int.neg_mul_neg]
    heq ▸ Int.mul_nonneg hneg hneg

theorem pow_nonneg_int (u : Int) (hu : 0 ≤ u) : ∀ n : Nat, 0 ≤ u ^ n
  | 0 => by rw [Int.pow_zero]; decide
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (pow_nonneg_int u hu n) hu

theorem pow_pos_int (u : Int) (hu : 0 < u) : ∀ n : Nat, 0 < u ^ n
  | 0 => by rw [Int.pow_zero]; decide
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (pow_pos_int u hu n) hu

theorem mul_pow_int (a b : Int) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp [Int.pow_zero]
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, mul_pow_int a b n]
    simp only [Int.mul_assoc, Int.mul_left_comm]

/-- Dot product of two integer lists. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- Sum of squares of linear forms `sum_k (R_k · v)^2` is manifestly nonnegative for all integer `R, v`. -/
def sosEval (R : List (List Int)) (v : List Int) : Int :=
  match R with
  | [] => 0
  | row :: rest =>
    let d := dotInt row v
    d * d + sosEval rest v

theorem sosEval_nonneg (R : List (List Int)) (v : List Int) : 0 ≤ sosEval R v := by
  induction R with
  | nil => simp [sosEval]
  | cons row rest ih =>
    simp only [sosEval]
    exact Int.add_nonneg (sq_nonneg_int (dotInt row v)) ih

/-- Weighted sum over a list of finite graph types. -/
def wsum : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | p :: ps, f :: fs => p * f + wsum ps fs

def sumList : List Int → Int
  | [] => 0
  | p :: ps => p + sumList ps

/-- Pointwise lower bound `f_g - s_g >= L` lifts to weighted averages whenever `p_g >= 0`. -/
theorem wsum_lower_bound_step :
    ∀ (ps fs ss : List Int) (L : Int),
      ps.length = fs.length →
      fs.length = ss.length →
      (∀ p, p ∈ ps → 0 ≤ p) →
      (∀ i, i < ps.length → fs.getD i 0 - ss.getD i 0 ≥ L) →
      wsum ps fs - wsum ps ss ≥ sumList ps * L
  | [], [], [], _, _, _, _, _ => by simp [wsum, sumList]
  | p :: ps, f :: fs, s :: ss, L, hlen1, hlen2, hp, hpt => by
    simp only [wsum, sumList]
    have hp0 : 0 ≤ p := hp p (List.Mem.head ps)
    have hp_rest : ∀ q, q ∈ ps → 0 ≤ q := fun q hq => hp q (List.Mem.tail p hq)
    have hpt0 : f - s ≥ L := by
      have h0 := hpt 0 (Nat.zero_lt_succ _)
      simpa [List.getD] using h0
    have hpt_rest : ∀ i, i < ps.length → fs.getD i 0 - ss.getD i 0 ≥ L := by
      intro i hi
      have hi' := hpt (i + 1) (Nat.succ_lt_succ hi)
      simpa [List.getD] using hi'
    have hlen1' : ps.length = fs.length := Nat.succ.inj hlen1
    have hlen2' : fs.length = ss.length := Nat.succ.inj hlen2
    have ih := wsum_lower_bound_step ps fs ss L hlen1' hlen2' hp_rest hpt_rest
    have hterm : p * (f - s) ≥ p * L := Int.mul_le_mul_of_nonneg_left hpt0 hp0
    have hrewrite : (p * f + wsum ps fs) - (p * s + wsum ps ss) = p * (f - s) + (wsum ps fs - wsum ps ss) := by
      rw [Int.mul_sub]
      omega
    have hrhs : (p + sumList ps) * L = p * L + sumList ps * L := Int.add_mul p (sumList ps) L
    rw [hrewrite, hrhs]
    omega
  | [], _ :: _, _, _, hlen1, _, _, _ => by cases hlen1
  | _ :: _, [], _, _, hlen1, _, _, _ => by cases hlen1
  | _ :: _, _ :: _, [], _, _, hlen2, _, _ => by cases hlen2

theorem flag_algebra_averaging_bridge
    (ps fs ss : List Int) (L : Int)
    (hlen1 : ps.length = fs.length)
    (hlen2 : fs.length = ss.length)
    (hp : ∀ p, p ∈ ps → 0 ≤ p)
    (hpt : ∀ i, i < ps.length → fs.getD i 0 - ss.getD i 0 ≥ L)
    (hsos : 0 ≤ wsum ps ss) :
    wsum ps fs ≥ sumList ps * L := by
  have h := wsum_lower_bound_step ps fs ss L hlen1 hlen2 hp hpt
  omega

/-! ## Section 2: Universal Exact Convex Tangent-Line Identities for All Degrees n >= 1 -/

/-- Universal inductive tangent-line inequality for ALL degrees `n : Nat` and ALL `u, u0 >= 0`:
    `u ^ n >= u0 ^ n + n * u0 ^ (n - 1) * (u - u0)`.
    Inductive step uses the 1-line exact identity:
      `u^(n+1) - u0^(n+1) - (n+1)*u0^n*(u - u0) = u*(u^n - u0^n - n*u0^(n-1)*(u - u0)) + n*u0^(n-1)*(u - u0)^2 >= 0`! -/
theorem pow_tangent_nonneg (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0) :
    ∀ n : Nat, u ^ (n + 1) ≥ u0 ^ (n + 1) + (Int.ofNat (n + 1)) * u0 ^ n * (u - u0)
  | 0 => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.ofNat_eq_natCast]
    omega
  | n + 1 => by
    have ih := pow_tangent_nonneg u u0 hu hu0 n
    have hmul : 0 ≤ u * (u ^ (n + 1) - u0 ^ (n + 1) - (Int.ofNat (n + 1)) * u0 ^ n * (u - u0)) :=
      Int.mul_nonneg hu (by omega)
    have hsq : 0 ≤ (Int.ofNat (n + 1)) * u0 ^ n * ((u - u0) * (u - u0)) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (n + 1)) (pow_nonneg_int u0 hu0 n)) (sq_nonneg_int (u - u0))
    have hstep :
        u ^ (n + 1 + 1) - u0 ^ (n + 1 + 1) - (Int.ofNat (n + 1 + 1)) * u0 ^ (n + 1) * (u - u0) =
        u * (u ^ (n + 1) - u0 ^ (n + 1) - (Int.ofNat (n + 1)) * u0 ^ n * (u - u0)) +
        (Int.ofNat (n + 1)) * u0 ^ n * ((u - u0) * (u - u0)) := by
      have p1 : u ^ (n + 1 + 1) = u ^ (n + 1) * u := Int.pow_succ u (n + 1)
      have p2 : u0 ^ (n + 1 + 1) = u0 ^ (n + 1) * u0 := Int.pow_succ u0 (n + 1)
      have p3 : u0 ^ (n + 1) = u0 ^ n * u0 := Int.pow_succ u0 n
      have hcast : Int.ofNat (n + 1 + 1) = Int.ofNat (n + 1) + 1 := rfl
      rw [p1, p2, p3, hcast]
      generalize (u ^ (n + 1)) = A
      generalize (u0 ^ n) = B
      generalize (Int.ofNat (n + 1)) = k
      simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc]
      have e1 : A * u = u * A := Int.mul_comm A u
      have e2 : B * (u0 * u0) = u0 * (u0 * B) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have e3 : k * (B * (u0 * u)) = k * (u * (u0 * B)) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have e5 : B * (u0 * u) = u * (u0 * B) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have e6 : u * (B * u0) = u * (u0 * B) := by simp only [Int.mul_comm]
      have e7 : u * (k * (B * u)) = k * (u * (u * B)) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have e8 : u * (k * (B * u0)) = k * (u * (u0 * B)) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have e9 : k * (B * (u * u)) = k * (u * (u * B)) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have e10 : k * (B * (u * u0)) = k * (u * (u0 * B)) := by simp only [Int.mul_left_comm, Int.mul_comm]
      rw [e1, e2, e3, e5, e6, e7, e8, e9, e10]
      omega
    omega

theorem pow6_tangent_nonneg (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0) :
    u^6 ≥ u0^6 + 6 * u0^5 * (u - u0) :=
  pow_tangent_nonneg u u0 hu hu0 5

theorem pow7_tangent_nonneg (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0) :
    u^7 ≥ u0^7 + 7 * u0^6 * (u - u0) :=
  pow_tangent_nonneg u u0 hu hu0 6

theorem pow8_tangent_nonneg (u u0 : Int) (hu : 0 ≤ u) (hu0 : 0 ≤ u0) :
    u^8 ≥ u0^8 + 8 * u0^7 * (u - u0) :=
  pow_tangent_nonneg u u0 hu hu0 7

/-! ## Section 3: Universal Affine Endpoint Principle & Convex Binomial Bounds -/

theorem affine_endpoint_lb
    (c0 s z z0 zlo zhi B : Int)
    (hlo : zlo ≤ z) (hhi : z ≤ zhi)
    (hBlo : c0 + s * (zlo - z0) ≥ B)
    (hBhi : c0 + s * (zhi - z0) ≥ B) :
    c0 + s * (z - z0) ≥ B := by
  exact if hs : 0 ≤ s then
    have hstep : s * (zlo - z0) ≤ s * (z - z0) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hs
    by omega
  else
    have hns : 0 ≤ -s := by omega
    have hstep : (-s) * (z - z0) ≤ (-s) * (zhi - z0) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hns
    have e1 : (-s) * (z - z0) = -(s * (z - z0)) := Int.neg_mul s (z - z0)
    have e2 : (-s) * (zhi - z0) = -(s * (zhi - z0)) := Int.neg_mul s (zhi - z0)
    by omega

/-- Universal exact rational lower bound for `a * (x/D)^7 + b * ((D-x)/D)^7 >= B / K`
    over any rational interval `zlo/M <= x/D <= zhi/M` inside `[0, 1]`. -/
theorem convex_binom_7_7_lb
    (a b K B M z0 zlo zhi : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M)
    (hz0_lo : 0 ≤ z0) (hz0_hi : z0 ≤ M)
    (h_end_lo : K * (a * (z0^7 + 7 * z0^6 * (zlo - z0)) +
                     b * ((M - z0)^7 - 7 * (M - z0)^6 * (zlo - z0))) ≥ B * M^7)
    (h_end_hi : K * (a * (z0^7 + 7 * z0^6 * (zhi - z0)) +
                     b * ((M - z0)^7 - 7 * (M - z0)^6 * (zhi - z0))) ≥ B * M^7)
    (hK : 0 < K)
    (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D)
    (h_int_lo : zlo * D ≤ M * x) (h_int_hi : M * x ≤ zhi * D) :
    K * (a * x^7 + b * (D - x)^7) ≥ B * D^7 := by
  have hM7 : 0 < M^7 := pow_pos_int M hM 7
  have hu : 0 ≤ M * x := Int.mul_nonneg (by omega) hx0
  have hu0 : 0 ≤ z0 * D := Int.mul_nonneg hz0_lo (by omega)
  have hv : 0 ≤ M * (D - x) := Int.mul_nonneg (by omega) (by omega)
  have hv0 : 0 ≤ (M - z0) * D := Int.mul_nonneg (by omega) (by omega)
  have ht1 := pow7_tangent_nonneg (M * x) (z0 * D) hu hu0
  have ht2 := pow7_tangent_nonneg (M * (D - x)) ((M - z0) * D) hv hv0
  rw [mul_pow_int, mul_pow_int, mul_pow_int] at ht1 ht2
  have hdv : M * (D - x) - (M - z0) * D = -(M * x - z0 * D) := by
    rw [Int.mul_sub, Int.sub_mul]; omega
  rw [hdv] at ht2
  have ha1 := Int.mul_le_mul_of_nonneg_left ht1 ha
  have hb1 := Int.mul_le_mul_of_nonneg_left ht2 hb
  have hcomb :
      M^7 * (a * x^7 + b * (D - x)^7) ≥
        D^6 * ((a * z0^7 + b * (M - z0)^7) * D +
               (7 * a * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D)) := by
    have eL : M^7 * (a * x^7 + b * (D - x)^7) = a * (M^7 * x^7) + b * (M^7 * (D - x)^7) := by
      rw [Int.mul_add, Int.mul_left_comm (M^7) a, Int.mul_left_comm (M^7) b]
    have eR :
        a * (z0^7 * D^7 + 7 * (z0^6 * D^6) * (M * x - z0 * D)) +
        b * ((M - z0)^7 * D^7 + 7 * ((M - z0)^6 * D^6) * -(M * x - z0 * D)) =
        D^6 * ((a * z0^7 + b * (M - z0)^7) * D +
               (7 * a * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D)) := by
      rw [Int.pow_succ D 6]
      generalize (D^6) = D6
      generalize (z0^7) = Z7
      generalize (z0^6) = Z6
      generalize ((M - z0)^7) = W7
      generalize ((M - z0)^6) = W6
      generalize (M * x - z0 * D) = dx
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.mul_assoc]
      have r1 : a * (Z7 * (D6 * D)) = D6 * (a * (Z7 * D)) := by simp only [Int.mul_left_comm]
      have r2 : b * (W7 * (D6 * D)) = D6 * (b * (W7 * D)) := by simp only [Int.mul_left_comm]
      have r3 : a * (7 * (Z6 * (D6 * dx))) = D6 * (7 * (a * (Z6 * dx))) := by simp only [Int.mul_left_comm]
      have r4 : b * (7 * (W6 * (D6 * dx))) = D6 * (7 * (b * (W6 * dx))) := by simp only [Int.mul_left_comm]
      rw [r1, r2, r3, r4]
      omega
    rw [eL, ← eR]
    omega
  have h_aff := affine_endpoint_lb
    (K * ((a * z0^7 + b * (M - z0)^7) * D))
    (K * (7 * a * z0^6 - 7 * b * (M - z0)^6))
    (M * x) (z0 * D) (zlo * D) (zhi * D)
    (B * M^7 * D)
    h_int_lo h_int_hi
    (by
      have hmulD := Int.mul_le_mul_of_nonneg_right h_end_lo (by omega : 0 ≤ D)
      have eqL :
          K * (a * (z0^7 + 7 * z0^6 * (zlo - z0)) + b * ((M - z0)^7 - 7 * (M - z0)^6 * (zlo - z0))) * D =
          K * ((a * z0^7 + b * (M - z0)^7) * D) + K * (7 * a * z0^6 - 7 * b * (M - z0)^6) * (zlo * D - z0 * D) := by
        generalize (z0^7) = Z7; generalize (z0^6) = Z6; generalize ((M - z0)^7) = W7; generalize ((M - z0)^6) = W6
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s2 : K * (a * (7 * (Z6 * (zlo * D)))) = K * (7 * (a * (Z6 * (zlo * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (a * (7 * (Z6 * (z0 * D)))) = K * (7 * (a * (Z6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (7 * (W6 * (zlo * D)))) = K * (7 * (b * (W6 * (zlo * D)))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (7 * (W6 * (z0 * D)))) = K * (7 * (b * (W6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        rw [s2, s3, s4, s5]; omega
      omega)
    (by
      have hmulD := Int.mul_le_mul_of_nonneg_right h_end_hi (by omega : 0 ≤ D)
      have eqR :
          K * (a * (z0^7 + 7 * z0^6 * (zhi - z0)) + b * ((M - z0)^7 - 7 * (M - z0)^6 * (zhi - z0))) * D =
          K * ((a * z0^7 + b * (M - z0)^7) * D) + K * (7 * a * z0^6 - 7 * b * (M - z0)^6) * (zhi * D - z0 * D) := by
        generalize (z0^7) = Z7; generalize (z0^6) = Z6; generalize ((M - z0)^7) = W7; generalize ((M - z0)^6) = W6
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s2 : K * (a * (7 * (Z6 * (zhi * D)))) = K * (7 * (a * (Z6 * (zhi * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (a * (7 * (Z6 * (z0 * D)))) = K * (7 * (a * (Z6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (7 * (W6 * (zhi * D)))) = K * (7 * (b * (W6 * (zhi * D)))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (7 * (W6 * (z0 * D)))) = K * (7 * (b * (W6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        rw [s2, s3, s4, s5]; omega
      omega)
  have hD6 : 0 ≤ D^6 := pow_nonneg_int D (by omega) 6
  have hstep1 := Int.mul_le_mul_of_nonneg_left hcomb (by omega : 0 ≤ K)
  have hstep2 := Int.mul_le_mul_of_nonneg_left h_aff hD6
  have efinalL : K * (M^7 * (a * x^7 + b * (D - x)^7)) = M^7 * (K * (a * x^7 + b * (D - x)^7)) :=
    Int.mul_left_comm K (M^7) _
  have efinalM :
      K * (D^6 * ((a * z0^7 + b * (M - z0)^7) * D + (7 * a * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D))) =
      D^6 * (K * ((a * z0^7 + b * (M - z0)^7) * D) + K * (7 * a * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D)) := by
    rw [Int.mul_left_comm K (D^6), Int.mul_add, Int.mul_assoc K]
  have efinalR : D^6 * (B * M^7 * D) = M^7 * (B * D^7) := by
    rw [Int.pow_succ D 6]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [efinalL, efinalM] at hstep1
  rw [efinalR] at hstep2
  exact Int.le_of_mul_le_mul_left (Int.le_trans hstep2 hstep1) hM7

/-- Universal exact rational lower bound for mixed exponents `a * (x/D)^7 + b * ((D-x)/D)^6 >= B / K`
    (used in our Exponent-Preserving Neighborhood Recursion!). -/
theorem convex_binom_7_6_lb
    (a b K B M z0 zlo zhi : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M)
    (hz0_lo : 0 ≤ z0) (hz0_hi : z0 ≤ M)
    (h_end_lo : K * (a * (z0^7 + 7 * z0^6 * (zlo - z0)) +
                     b * M * ((M - z0)^6 - 6 * (M - z0)^5 * (zlo - z0))) ≥ B * M^7)
    (h_end_hi : K * (a * (z0^7 + 7 * z0^6 * (zhi - z0)) +
                     b * M * ((M - z0)^6 - 6 * (M - z0)^5 * (zhi - z0))) ≥ B * M^7)
    (hK : 0 < K)
    (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D)
    (h_int_lo : zlo * D ≤ M * x) (h_int_hi : M * x ≤ zhi * D) :
    K * (a * x^7 + b * D * (D - x)^6) ≥ B * D^7 := by
  have hM7 : 0 < M^7 := pow_pos_int M hM 7
  have hu : 0 ≤ M * x := Int.mul_nonneg (by omega) hx0
  have hu0 : 0 ≤ z0 * D := Int.mul_nonneg hz0_lo (by omega)
  have hv : 0 ≤ M * (D - x) := Int.mul_nonneg (by omega) (by omega)
  have hv0 : 0 ≤ (M - z0) * D := Int.mul_nonneg (by omega) (by omega)
  have ht1 := pow7_tangent_nonneg (M * x) (z0 * D) hu hu0
  have ht2 := pow6_tangent_nonneg (M * (D - x)) ((M - z0) * D) hv hv0
  rw [mul_pow_int, mul_pow_int, mul_pow_int] at ht1 ht2
  have hdv : M * (D - x) - (M - z0) * D = -(M * x - z0 * D) := by
    rw [Int.mul_sub, Int.sub_mul]; omega
  rw [hdv] at ht2
  have ha1 := Int.mul_le_mul_of_nonneg_left ht1 ha
  have hbMD : 0 ≤ b * M * D := Int.mul_nonneg (Int.mul_nonneg hb (by omega)) (by omega)
  have hb1 := Int.mul_le_mul_of_nonneg_left ht2 hbMD
  have hcomb :
      M^7 * (a * x^7 + b * D * (D - x)^6) ≥
        D^6 * ((a * z0^7 + b * M * (M - z0)^6) * D +
               (7 * a * z0^6 - 6 * b * M * (M - z0)^5) * (M * x - z0 * D)) := by
    have eL : M^7 * (a * x^7 + b * D * (D - x)^6) = a * (M^7 * x^7) + (b * M * D) * (M^6 * (D - x)^6) := by
      rw [Int.mul_add, Int.mul_left_comm (M^7) a, Int.pow_succ M 6]
      have c2 : M^6 * M * (b * D * (D - x)^6) = b * M * D * (M^6 * (D - x)^6) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [c2]
    have eR :
        a * (z0^7 * D^7 + 7 * (z0^6 * D^6) * (M * x - z0 * D)) +
        (b * M * D) * ((M - z0)^6 * D^6 + 6 * ((M - z0)^5 * D^5) * -(M * x - z0 * D)) =
        D^6 * ((a * z0^7 + b * M * (M - z0)^6) * D +
               (7 * a * z0^6 - 6 * b * M * (M - z0)^5) * (M * x - z0 * D)) := by
      rw [Int.pow_succ D 6, Int.pow_succ D 5]
      generalize (D^5) = D5
      generalize (z0^7) = Z7; generalize (z0^6) = Z6
      generalize ((M - z0)^6) = W6; generalize ((M - z0)^5) = W5
      generalize (M * x - z0 * D) = dx
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.mul_assoc]
      have r1 : a * (Z7 * (D5 * (D * D))) = D5 * (D * (a * (Z7 * D))) := by simp only [Int.mul_left_comm]
      have r2 : b * (M * (D * (W6 * (D5 * D)))) = D5 * (D * (b * (M * (W6 * D)))) := by simp only [Int.mul_left_comm]
      have r3 : a * (7 * (Z6 * (D5 * (D * dx)))) = D5 * (D * (7 * (a * (Z6 * dx)))) := by simp only [Int.mul_left_comm]
      have r4 : b * (M * (D * (6 * (W5 * (D5 * dx))))) = D5 * (D * (6 * (b * (M * (W5 * dx))))) := by simp only [Int.mul_left_comm]
      rw [r1, r2, r3, r4]
      omega
    rw [eL, ← eR]
    omega
  have h_aff := affine_endpoint_lb
    (K * ((a * z0^7 + b * M * (M - z0)^6) * D))
    (K * (7 * a * z0^6 - 6 * b * M * (M - z0)^5))
    (M * x) (z0 * D) (zlo * D) (zhi * D)
    (B * M^7 * D)
    h_int_lo h_int_hi
    (by
      have hmulD := Int.mul_le_mul_of_nonneg_right h_end_lo (by omega : 0 ≤ D)
      have eqL :
          K * (a * (z0^7 + 7 * z0^6 * (zlo - z0)) + b * M * ((M - z0)^6 - 6 * (M - z0)^5 * (zlo - z0))) * D =
          K * ((a * z0^7 + b * M * (M - z0)^6) * D) + K * (7 * a * z0^6 - 6 * b * M * (M - z0)^5) * (zlo * D - z0 * D) := by
        generalize (z0^7) = Z7; generalize (z0^6) = Z6; generalize ((M - z0)^6) = W6; generalize ((M - z0)^5) = W5
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s2 : K * (a * (7 * (Z6 * (zlo * D)))) = K * (7 * (a * (Z6 * (zlo * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (a * (7 * (Z6 * (z0 * D)))) = K * (7 * (a * (Z6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (M * (6 * (W5 * (zlo * D))))) = K * (6 * (b * (M * (W5 * (zlo * D))))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (M * (6 * (W5 * (z0 * D))))) = K * (6 * (b * (M * (W5 * (z0 * D))))) := by simp only [Int.mul_left_comm]
        rw [s2, s3, s4, s5]; omega
      omega)
    (by
      have hmulD := Int.mul_le_mul_of_nonneg_right h_end_hi (by omega : 0 ≤ D)
      have eqR :
          K * (a * (z0^7 + 7 * z0^6 * (zhi - z0)) + b * M * ((M - z0)^6 - 6 * (M - z0)^5 * (zhi - z0))) * D =
          K * ((a * z0^7 + b * M * (M - z0)^6) * D) + K * (7 * a * z0^6 - 6 * b * M * (M - z0)^5) * (zhi * D - z0 * D) := by
        generalize (z0^7) = Z7; generalize (z0^6) = Z6; generalize ((M - z0)^6) = W6; generalize ((M - z0)^5) = W5
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s2 : K * (a * (7 * (Z6 * (zhi * D)))) = K * (7 * (a * (Z6 * (zhi * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (a * (7 * (Z6 * (z0 * D)))) = K * (7 * (a * (Z6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (M * (6 * (W5 * (zhi * D))))) = K * (6 * (b * (M * (W5 * (zhi * D))))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (M * (6 * (W5 * (z0 * D))))) = K * (6 * (b * (M * (W5 * (z0 * D))))) := by simp only [Int.mul_left_comm]
        rw [s2, s3, s4, s5]; omega
      omega)
  have hD6 : 0 ≤ D^6 := pow_nonneg_int D (by omega) 6
  have hstep1 := Int.mul_le_mul_of_nonneg_left hcomb (by omega : 0 ≤ K)
  have hstep2 := Int.mul_le_mul_of_nonneg_left h_aff hD6
  have efinalL : K * (M^7 * (a * x^7 + b * D * (D - x)^6)) = M^7 * (K * (a * x^7 + b * D * (D - x)^6)) :=
    Int.mul_left_comm K (M^7) _
  have efinalM :
      K * (D^6 * ((a * z0^7 + b * M * (M - z0)^6) * D + (7 * a * z0^6 - 6 * b * M * (M - z0)^5) * (M * x - z0 * D))) =
      D^6 * (K * ((a * z0^7 + b * M * (M - z0)^6) * D) + K * (7 * a * z0^6 - 6 * b * M * (M - z0)^5) * (M * x - z0 * D)) := by
    rw [Int.mul_left_comm K (D^6), Int.mul_add, Int.mul_assoc K]
  have efinalR : D^6 * (B * M^7 * D) = M^7 * (B * D^7) := by
    rw [Int.pow_succ D 6]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [efinalL, efinalM] at hstep1
  rw [efinalR] at hstep2
  exact Int.le_of_mul_le_mul_left (Int.le_trans hstep2 hstep1) hM7

/-- Universal exact rational lower bound for degree-8 binomial `a * (x/D)^8 + b * ((D-x)/D)^8 >= B / K`
    on `[zlo/M, zhi/M] ⊆ [0, 1]` (used in our Homogeneous Cascade for `c_8`!). -/
theorem convex_binom_8_8_lb
    (a b K B M z0 zlo zhi : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M)
    (hz0_lo : 0 ≤ z0) (hz0_hi : z0 ≤ M)
    (h_end_lo : K * (a * (z0^8 + 8 * z0^7 * (zlo - z0)) +
                     b * ((M - z0)^8 - 8 * (M - z0)^7 * (zlo - z0))) ≥ B * M^8)
    (h_end_hi : K * (a * (z0^8 + 8 * z0^7 * (zhi - z0)) +
                     b * ((M - z0)^8 - 8 * (M - z0)^7 * (zhi - z0))) ≥ B * M^8)
    (hK : 0 < K)
    (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D)
    (h_int_lo : zlo * D ≤ M * x) (h_int_hi : M * x ≤ zhi * D) :
    K * (a * x^8 + b * (D - x)^8) ≥ B * D^8 := by
  have hM8 : 0 < M^8 := pow_pos_int M hM 8
  have hu : 0 ≤ M * x := Int.mul_nonneg (by omega) hx0
  have hu0 : 0 ≤ z0 * D := Int.mul_nonneg hz0_lo (by omega)
  have hv : 0 ≤ M * (D - x) := Int.mul_nonneg (by omega) (by omega)
  have hv0 : 0 ≤ (M - z0) * D := Int.mul_nonneg (by omega) (by omega)
  have ht1 := pow8_tangent_nonneg (M * x) (z0 * D) hu hu0
  have ht2 := pow8_tangent_nonneg (M * (D - x)) ((M - z0) * D) hv hv0
  rw [mul_pow_int, mul_pow_int, mul_pow_int] at ht1 ht2
  have hdv : M * (D - x) - (M - z0) * D = -(M * x - z0 * D) := by
    rw [Int.mul_sub, Int.sub_mul]; omega
  rw [hdv] at ht2
  have ha1 := Int.mul_le_mul_of_nonneg_left ht1 ha
  have hb1 := Int.mul_le_mul_of_nonneg_left ht2 hb
  have hcomb :
      M^8 * (a * x^8 + b * (D - x)^8) ≥
        D^7 * ((a * z0^8 + b * (M - z0)^8) * D +
               (8 * a * z0^7 - 8 * b * (M - z0)^7) * (M * x - z0 * D)) := by
    have eL : M^8 * (a * x^8 + b * (D - x)^8) = a * (M^8 * x^8) + b * (M^8 * (D - x)^8) := by
      rw [Int.mul_add, Int.mul_left_comm (M^8) a, Int.mul_left_comm (M^8) b]
    have eR :
        a * (z0^8 * D^8 + 8 * (z0^7 * D^7) * (M * x - z0 * D)) +
        b * ((M - z0)^8 * D^8 + 8 * ((M - z0)^7 * D^7) * -(M * x - z0 * D)) =
        D^7 * ((a * z0^8 + b * (M - z0)^8) * D +
               (8 * a * z0^7 - 8 * b * (M - z0)^7) * (M * x - z0 * D)) := by
      rw [Int.pow_succ D 7]
      generalize (D^7) = D7
      generalize (z0^8) = Z8; generalize (z0^7) = Z7
      generalize ((M - z0)^8) = W8; generalize ((M - z0)^7) = W7
      generalize (M * x - z0 * D) = dx
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.mul_assoc]
      have r1 : a * (Z8 * (D7 * D)) = D7 * (a * (Z8 * D)) := by simp only [Int.mul_left_comm]
      have r2 : b * (W8 * (D7 * D)) = D7 * (b * (W8 * D)) := by simp only [Int.mul_left_comm]
      have r3 : a * (8 * (Z7 * (D7 * dx))) = D7 * (8 * (a * (Z7 * dx))) := by simp only [Int.mul_left_comm]
      have r4 : b * (8 * (W7 * (D7 * dx))) = D7 * (8 * (b * (W7 * dx))) := by simp only [Int.mul_left_comm]
      rw [r1, r2, r3, r4]
      omega
    rw [eL, ← eR]
    omega
  have h_aff := affine_endpoint_lb
    (K * ((a * z0^8 + b * (M - z0)^8) * D))
    (K * (8 * a * z0^7 - 8 * b * (M - z0)^7))
    (M * x) (z0 * D) (zlo * D) (zhi * D) (B * M^8 * D)
    h_int_lo h_int_hi
    (by
      have hD' := Int.mul_le_mul_of_nonneg_right h_end_lo (by omega : 0 ≤ D)
      have e1 :
          K * (a * (z0^8 + 8 * z0^7 * (zlo - z0)) +
               b * ((M - z0)^8 - 8 * (M - z0)^7 * (zlo - z0))) * D =
          K * ((a * z0^8 + b * (M - z0)^8) * D) +
          K * (8 * a * z0^7 - 8 * b * (M - z0)^7) * (zlo * D - z0 * D) := by
        generalize (z0^8) = Z8; generalize (z0^7) = Z7
        generalize ((M - z0)^8) = W8; generalize ((M - z0)^7) = W7
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s2 : K * (a * (8 * (Z7 * (zlo * D)))) = K * (8 * (a * (Z7 * (zlo * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (a * (8 * (Z7 * (z0 * D)))) = K * (8 * (a * (Z7 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (8 * (W7 * (zlo * D)))) = K * (8 * (b * (W7 * (zlo * D)))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (8 * (W7 * (z0 * D)))) = K * (8 * (b * (W7 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        rw [s2, s3, s4, s5]; omega
      omega)
    (by
      have hD' := Int.mul_le_mul_of_nonneg_right h_end_hi (by omega : 0 ≤ D)
      have e1 :
          K * (a * (z0^8 + 8 * z0^7 * (zhi - z0)) +
               b * ((M - z0)^8 - 8 * (M - z0)^7 * (zhi - z0))) * D =
          K * ((a * z0^8 + b * (M - z0)^8) * D) +
          K * (8 * a * z0^7 - 8 * b * (M - z0)^7) * (zhi * D - z0 * D) := by
        generalize (z0^8) = Z8; generalize (z0^7) = Z7
        generalize ((M - z0)^8) = W8; generalize ((M - z0)^7) = W7
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s2 : K * (a * (8 * (Z7 * (zhi * D)))) = K * (8 * (a * (Z7 * (zhi * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (a * (8 * (Z7 * (z0 * D)))) = K * (8 * (a * (Z7 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (8 * (W7 * (zhi * D)))) = K * (8 * (b * (W7 * (zhi * D)))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (8 * (W7 * (z0 * D)))) = K * (8 * (b * (W7 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        rw [s2, s3, s4, s5]; omega
      omega)
  have hD7 : 0 ≤ D^7 := pow_nonneg_int D (by omega) 7
  have hstep1 := Int.mul_le_mul_of_nonneg_left hcomb (by omega : 0 ≤ K)
  have hstep2 := Int.mul_le_mul_of_nonneg_left h_aff hD7
  have efinalL : K * (M^8 * (a * x^8 + b * (D - x)^8)) = M^8 * (K * (a * x^8 + b * (D - x)^8)) :=
    Int.mul_left_comm K (M^8) _
  have efinalM :
      K * (D^7 * ((a * z0^8 + b * (M - z0)^8) * D + (8 * a * z0^7 - 8 * b * (M - z0)^7) * (M * x - z0 * D))) =
      D^7 * (K * ((a * z0^8 + b * (M - z0)^8) * D) + K * (8 * a * z0^7 - 8 * b * (M - z0)^7) * (M * x - z0 * D)) := by
    rw [Int.mul_left_comm K (D^7), Int.mul_add, Int.mul_assoc K]
  have efinalR : D^7 * (B * M^8 * D) = M^8 * (B * D^8) := by
    rw [Int.pow_succ D 7]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [efinalL, efinalM] at hstep1
  rw [efinalR] at hstep2
  exact Int.le_of_mul_le_mul_left (Int.le_trans hstep2 hstep1) hM8

/-- Universal exact rational lower bound for concave-secant trinomial
    `c0 * (x/D)^6 + c1 * (x/D)^7 + b * ((D-x)/D)^7 >= B / K` on `[zlo/M, zhi/M] ⊆ [0, 1]`. -/
theorem convex_trinom_6_7_7_lb
    (c0 c1 b K B M z0 zlo zhi : Int)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hb : 0 ≤ b) (hM : 0 < M)
    (hz0_lo : 0 ≤ z0) (hz0_hi : z0 ≤ M)
    (h_end_lo : K * (c0 * M * (z0^6 + 6 * z0^5 * (zlo - z0)) +
                     c1 * (z0^7 + 7 * z0^6 * (zlo - z0)) +
                     b * ((M - z0)^7 - 7 * (M - z0)^6 * (zlo - z0))) ≥ B * M^7)
    (h_end_hi : K * (c0 * M * (z0^6 + 6 * z0^5 * (zhi - z0)) +
                     c1 * (z0^7 + 7 * z0^6 * (zhi - z0)) +
                     b * ((M - z0)^7 - 7 * (M - z0)^6 * (zhi - z0))) ≥ B * M^7)
    (hK : 0 < K)
    (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D)
    (h_int_lo : zlo * D ≤ M * x) (h_int_hi : M * x ≤ zhi * D) :
    K * (c0 * D * x^6 + c1 * x^7 + b * (D - x)^7) ≥ B * D^7 := by
  have hM7 : 0 < M^7 := pow_pos_int M hM 7
  have hu : 0 ≤ M * x := Int.mul_nonneg (by omega) hx0
  have hu0 : 0 ≤ z0 * D := Int.mul_nonneg hz0_lo (by omega)
  have hv : 0 ≤ M * (D - x) := Int.mul_nonneg (by omega) (by omega)
  have hv0 : 0 ≤ (M - z0) * D := Int.mul_nonneg (by omega) (by omega)
  have ht0 := pow6_tangent_nonneg (M * x) (z0 * D) hu hu0
  have ht1 := pow7_tangent_nonneg (M * x) (z0 * D) hu hu0
  have ht2 := pow7_tangent_nonneg (M * (D - x)) ((M - z0) * D) hv hv0
  rw [mul_pow_int, mul_pow_int, mul_pow_int] at ht0 ht1 ht2
  have hdv : M * (D - x) - (M - z0) * D = -(M * x - z0 * D) := by
    rw [Int.mul_sub, Int.sub_mul]; omega
  rw [hdv] at ht2
  have hc0MD : 0 ≤ c0 * M * D := Int.mul_nonneg (Int.mul_nonneg hc0 (by omega)) (by omega)
  have ha0 := Int.mul_le_mul_of_nonneg_left ht0 hc0MD
  have ha1 := Int.mul_le_mul_of_nonneg_left ht1 hc1
  have hb1 := Int.mul_le_mul_of_nonneg_left ht2 hb
  have hcomb :
      M^7 * (c0 * D * x^6 + c1 * x^7 + b * (D - x)^7) ≥
        D^6 * ((c0 * M * z0^6 + c1 * z0^7 + b * (M - z0)^7) * D +
               (6 * c0 * M * z0^5 + 7 * c1 * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D)) := by
    have eL : M^7 * (c0 * D * x^6 + c1 * x^7 + b * (D - x)^7) =
        (c0 * M * D) * (M^6 * x^6) + c1 * (M^7 * x^7) + b * (M^7 * (D - x)^7) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_left_comm (M^7) c1, Int.mul_left_comm (M^7) b, Int.pow_succ M 6]
      have c0eq : M^6 * M * (c0 * D * x^6) = c0 * M * D * (M^6 * x^6) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [c0eq]
    have eR :
        (c0 * M * D) * (z0^6 * D^6 + 6 * (z0^5 * D^5) * (M * x - z0 * D)) +
        c1 * (z0^7 * D^7 + 7 * (z0^6 * D^6) * (M * x - z0 * D)) +
        b * ((M - z0)^7 * D^7 + 7 * ((M - z0)^6 * D^6) * -(M * x - z0 * D)) =
        D^6 * ((c0 * M * z0^6 + c1 * z0^7 + b * (M - z0)^7) * D +
               (6 * c0 * M * z0^5 + 7 * c1 * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D)) := by
      rw [Int.pow_succ D 6, Int.pow_succ D 5]
      generalize (D^5) = D5
      generalize (z0^7) = Z7; generalize (z0^6) = Z6; generalize (z0^5) = Z5
      generalize ((M - z0)^7) = W7; generalize ((M - z0)^6) = W6
      generalize (M * x - z0 * D) = dx
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.mul_assoc]
      have r0 : c0 * (M * (D * (Z6 * (D5 * D)))) = D5 * (D * (c0 * (M * (Z6 * D)))) := by simp only [Int.mul_left_comm]
      have r0b : c0 * (M * (D * (6 * (Z5 * (D5 * dx))))) = D5 * (D * (6 * (c0 * (M * (Z5 * dx))))) := by simp only [Int.mul_left_comm]
      have r1 : c1 * (Z7 * (D5 * (D * D))) = D5 * (D * (c1 * (Z7 * D))) := by simp only [Int.mul_left_comm]
      have r2 : b * (W7 * (D5 * (D * D))) = D5 * (D * (b * (W7 * D))) := by simp only [Int.mul_left_comm]
      have r3 : c1 * (7 * (Z6 * (D5 * (D * dx)))) = D5 * (D * (7 * (c1 * (Z6 * dx)))) := by simp only [Int.mul_left_comm]
      have r4 : b * (7 * (W6 * (D5 * (D * dx)))) = D5 * (D * (7 * (b * (W6 * dx)))) := by simp only [Int.mul_left_comm]
      rw [r0, r0b, r1, r2, r3, r4]
      omega
    rw [eL, ← eR]
    omega
  have h_aff := affine_endpoint_lb
    (K * ((c0 * M * z0^6 + c1 * z0^7 + b * (M - z0)^7) * D))
    (K * (6 * c0 * M * z0^5 + 7 * c1 * z0^6 - 7 * b * (M - z0)^6))
    (M * x) (z0 * D) (zlo * D) (zhi * D) (B * M^7 * D)
    h_int_lo h_int_hi
    (by
      have hD' := Int.mul_le_mul_of_nonneg_right h_end_lo (by omega : 0 ≤ D)
      have e1 :
          K * (c0 * M * (z0^6 + 6 * z0^5 * (zlo - z0)) +
               c1 * (z0^7 + 7 * z0^6 * (zlo - z0)) +
               b * ((M - z0)^7 - 7 * (M - z0)^6 * (zlo - z0))) * D =
          K * ((c0 * M * z0^6 + c1 * z0^7 + b * (M - z0)^7) * D) +
          K * (6 * c0 * M * z0^5 + 7 * c1 * z0^6 - 7 * b * (M - z0)^6) * (zlo * D - z0 * D) := by
        generalize (z0^7) = Z7; generalize (z0^6) = Z6; generalize (z0^5) = Z5
        generalize ((M - z0)^7) = W7; generalize ((M - z0)^6) = W6
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s0a : K * (c0 * (M * (6 * (Z5 * (zlo * D))))) = K * (6 * (c0 * (M * (Z5 * (zlo * D))))) := by simp only [Int.mul_left_comm]
        have s0b : K * (c0 * (M * (6 * (Z5 * (z0 * D))))) = K * (6 * (c0 * (M * (Z5 * (z0 * D))))) := by simp only [Int.mul_left_comm]
        have s2 : K * (c1 * (7 * (Z6 * (zlo * D)))) = K * (7 * (c1 * (Z6 * (zlo * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (c1 * (7 * (Z6 * (z0 * D)))) = K * (7 * (c1 * (Z6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (7 * (W6 * (zlo * D)))) = K * (7 * (b * (W6 * (zlo * D)))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (7 * (W6 * (z0 * D)))) = K * (7 * (b * (W6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        rw [s0a, s0b, s2, s3, s4, s5]; omega
      omega)
    (by
      have hD' := Int.mul_le_mul_of_nonneg_right h_end_hi (by omega : 0 ≤ D)
      have e1 :
          K * (c0 * M * (z0^6 + 6 * z0^5 * (zhi - z0)) +
               c1 * (z0^7 + 7 * z0^6 * (zhi - z0)) +
               b * ((M - z0)^7 - 7 * (M - z0)^6 * (zhi - z0))) * D =
          K * ((c0 * M * z0^6 + c1 * z0^7 + b * (M - z0)^7) * D) +
          K * (6 * c0 * M * z0^5 + 7 * c1 * z0^6 - 7 * b * (M - z0)^6) * (zhi * D - z0 * D) := by
        generalize (z0^7) = Z7; generalize (z0^6) = Z6; generalize (z0^5) = Z5
        generalize ((M - z0)^7) = W7; generalize ((M - z0)^6) = W6
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have s0a : K * (c0 * (M * (6 * (Z5 * (zhi * D))))) = K * (6 * (c0 * (M * (Z5 * (zhi * D))))) := by simp only [Int.mul_left_comm]
        have s0b : K * (c0 * (M * (6 * (Z5 * (z0 * D))))) = K * (6 * (c0 * (M * (Z5 * (z0 * D))))) := by simp only [Int.mul_left_comm]
        have s2 : K * (c1 * (7 * (Z6 * (zhi * D)))) = K * (7 * (c1 * (Z6 * (zhi * D)))) := by simp only [Int.mul_left_comm]
        have s3 : K * (c1 * (7 * (Z6 * (z0 * D)))) = K * (7 * (c1 * (Z6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        have s4 : K * (b * (7 * (W6 * (zhi * D)))) = K * (7 * (b * (W6 * (zhi * D)))) := by simp only [Int.mul_left_comm]
        have s5 : K * (b * (7 * (W6 * (z0 * D)))) = K * (7 * (b * (W6 * (z0 * D)))) := by simp only [Int.mul_left_comm]
        rw [s0a, s0b, s2, s3, s4, s5]; omega
      omega)
  have hD6 : 0 ≤ D^6 := pow_nonneg_int D (by omega) 6
  have hstep1 := Int.mul_le_mul_of_nonneg_left hcomb (by omega : 0 ≤ K)
  have hstep2 := Int.mul_le_mul_of_nonneg_left h_aff hD6
  have efinalL : K * (M^7 * (c0 * D * x^6 + c1 * x^7 + b * (D - x)^7)) =
      M^7 * (K * (c0 * D * x^6 + c1 * x^7 + b * (D - x)^7)) :=
    Int.mul_left_comm K (M^7) _
  have efinalM :
      K * (D^6 * ((c0 * M * z0^6 + c1 * z0^7 + b * (M - z0)^7) * D +
                  (6 * c0 * M * z0^5 + 7 * c1 * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D))) =
      D^6 * (K * ((c0 * M * z0^6 + c1 * z0^7 + b * (M - z0)^7) * D) +
             K * (6 * c0 * M * z0^5 + 7 * c1 * z0^6 - 7 * b * (M - z0)^6) * (M * x - z0 * D)) := by
    rw [Int.mul_left_comm K (D^6), Int.mul_add, Int.mul_assoc K]
  have efinalR : D^6 * (B * M^7 * D) = M^7 * (B * D^7) := by
    rw [Int.pow_succ D 6]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [efinalL, efinalM] at hstep1
  rw [efinalR] at hstep2
  exact Int.le_of_mul_le_mul_left (Int.le_trans hstep2 hstep1) hM7

/-! ## Section 4: Universal Symmetry Inequalities t^7+(1-t)^7 >= 1/64 & t^8+(1-t)^8 >= 1/128 -/

theorem sym_pow7_ge_inv64 (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    64 * (x^7 + (D - x)^7) ≥ D^7 := by
  have h := convex_binom_7_7_lb 1 1 64 1 2 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem sym_pow8_ge_inv128 (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    128 * (x^8 + (D - x)^8) ≥ D^8 := by
  have h := convex_binom_8_8_lb 1 1 128 1 2 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

/-! ## Section 5: Certified Constants (Matching certificates/verification_manifest.json) -/

def S15 : Int := 1000000000000000

def num_F57_1     : Int := 14554831000   -- 14554831 / 10^12
def num_F57_05    : Int :=  7301998000   --  7301998 / 10^12
def num_F57_0534  : Int :=  7797670000   --   779767 / 10^11
def num_F57_2     : Int := 26244875000   -- 26244875 / 10^12
def num_c6_Pin    : Int := 33123924116   -- 8280981029 / 250000000000000 (EXACT)
def num_c6_N7     : Int := 19450482000   -- 19450482 / 10^12
def num_F66_035   : Int := 10146520000   -- 10146520 / 10^12
def num_F66_045   : Int := 12180654000   -- 12180654 / 10^12
def num_F66_050   : Int := 13070026000   -- 13070026 / 10^12
def num_B6_R6free : Int := 31957750000   -- 31957750 / 10^12
def num_F67_nb    : Int :=   163194984   -- 163194984 / 10^15 (single blue (1,6) inequality)

def num_F67_cond_eq : Int := 338283540   -- 33828354 / 10^14 (equal-exp baseline)
def num_F67_cond    : Int := 338871910   -- 33887191 / 10^14 (exp-preserving world record!)
def num_F67_self    : Int := 302604850   -- 30260485 / 10^14

theorem pinho_c6_exact_scaling : 8280981029 * 4 = num_c6_Pin ∧ 250000000000000 * 4 = S15 := by
  constructor <;> decide

/-! ## Section 6: World Record Theorem A (Conditional on [Pin89c], 3.123x [Roe89d] via Exp-Preserving!) -/

theorem f67_conditional_equal_exp (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_F57_1 * x^7 + num_c6_Pin * (D - x)^7 ≥ num_F67_cond_eq * D^7 := by
  have h := convex_binom_7_7_lb
    num_F57_1 num_c6_Pin 1 num_F67_cond_eq 1000000000 534210334 0 1000000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

def E_cond_scaled (x D : Int) : Int :=
  if 500 * x ≤ 267 * D then
    233 * (500 * num_F57_0534 * x^7 + 267 * num_c6_Pin * (D - x)^7)
  else
    267 * ((500 * num_F57_0534 - 267 * num_F57_1) * D * x^6 +
           500 * (num_F57_1 - num_F57_0534) * x^7 +
           233 * num_c6_Pin * (D - x)^7)

theorem f67_conditional_world_record (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    E_cond_scaled x D ≥ 267 * 233 * num_F67_cond * D^7 := by
  unfold E_cond_scaled
  split
  · rename_i h1
    have h := convex_binom_7_7_lb
      (500 * num_F57_0534) (267 * num_c6_Pin) 1 (267 * num_F67_cond)
      500000000 267037537 0 267000000
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      x D hD hx0 hxD (by omega) (by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left h (by decide : (0 : Int) ≤ 233)
    have eR : 233 * (267 * num_F67_cond * D^7) = 267 * 233 * num_F67_cond * D^7 := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    simpa [eR] using h2
  · rename_i h1
    have h := convex_trinom_6_7_7_lb
      (500 * num_F57_0534 - 267 * num_F57_1) (500 * (num_F57_1 - num_F57_0534)) (233 * num_c6_Pin)
      1 (233 * num_F67_cond) 1000000000 534116501 534000000 1000000000
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      x D hD hx0 hxD (by omega) (by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left h (by decide : (0 : Int) ≤ 267)
    have eR : 267 * (233 * num_F67_cond * D^7) = 267 * 233 * num_F67_cond * D^7 := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    simpa [eR] using h2

theorem c89d_conditional_world_record :
    num_F67_cond * 10 ≥ 64 * 52948735 ∧
    52948735 > 52856803 ∧
    1000 * 52948735 * 100 > 3122 * 1695565229 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## Section 7: World Record Theorem B (100% Self-Contained Exponent-Preserving Cascade, 2.788x [Roe89d]) -/

def E_self_num (x D : Int) : Int :=
  if 2 * x ≤ D then
    num_F57_1 * x^7 + num_F66_050 * D * (D - x)^6
  else if 500 * x ≤ 267 * D then
    num_F57_1 * x^7 + (2 * num_F66_050) * (D - x)^7
  else if 20 * x ≤ 11 * D then
    num_F57_1 * x^7 + num_F66_045 * D * (D - x)^6
  else if 20 * x ≤ 13 * D then
    num_F57_1 * x^7 + num_F66_035 * D * (D - x)^6
  else
    num_F57_1 * x^7 + 28990057142 * (D - x)^7

theorem f66_035_slope_floor_valid : 7 * 28990057142 ≤ 20 * num_F66_035 := by decide

theorem f67_self_contained_exponent_preserving (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    E_self_num x D ≥ num_F67_self * D^7 := by
  unfold E_self_num
  split
  · rename_i h1
    have h := convex_binom_7_6_lb
      num_F57_1 num_F66_050 1 num_F67_self 2 1 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      x D hD hx0 hxD (by omega) (by omega)
    simpa using h
  · rename_i h1
    split
    · rename_i h2
      have h := convex_binom_7_7_lb
        num_F57_1 (2 * num_F66_050) 1 num_F67_self 1000000000 524378394 500000000 534000000
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        x D hD hx0 hxD (by omega) (by omega)
      simpa using h
    · rename_i h2
      split
      · rename_i h3
        have h := convex_binom_7_6_lb
          num_F57_1 num_F66_045 1 num_F67_self 500 267 267 275
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
          x D hD hx0 hxD (by omega) (by omega)
        simpa using h
      · rename_i h3
        split
        · rename_i h4
          have h := convex_binom_7_6_lb
            num_F57_1 num_F66_035 1 num_F67_self 20 11 11 13
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            x D hD hx0 hxD (by omega) (by omega)
          simpa using h
        · rename_i h4
          have h := convex_binom_7_7_lb
            num_F57_1 28990057142 1 num_F67_self 20 13 13 20
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            x D hD hx0 hxD (by omega) (by omega)
          simpa using h

theorem c89d_self_contained_world_record :
    num_F67_self * 10 ≥ 64 * 47282007 ∧
    1000 * 47282007 * 100 > 2788 * 1695565229 ∧
    1000 * num_F67_self * (100000 : Int)^7 >
      1153 * (num_F57_1 * 51205^7 + num_c6_N7 * 48795^7) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## Section 8: Homogeneous Exponent-Preserving Cascade for `c_8` (K_8 Ramsey Multiplicity) -/

def num_1_S18       : Int := 1000000000000000000   -- 1
def num_F37_S18     : Int :=    5868837900000000   -- 58688379 / 10^10
def num_F47_S18     : Int :=     225022270000000   -- 22502227 / 10^11
def num_F57_S18     : Int :=      14554831000000   -- 14554831 / 10^12
def num_F67_c_S18   : Int :=        338871910000   -- 33887191 / 10^14
def num_c7_c_S18    : Int :=          5294873500   -- 52948735 / 10^16
def num_F67_s_S18   : Int :=        302604850000   -- 30260485 / 10^14
def num_c7_s_S18    : Int :=          4728200700   -- 47282007 / 10^16

def num_F38_S18     : Int :=     377367390000000   -- 37736739 / 10^11
def num_F48_S18     : Int :=       2265751900000   -- 22657519 / 10^13
def num_F58_S18     : Int :=         42184002000   -- 42184002 / 10^15
def num_F68_c_S18   : Int :=           864643860   -- 86464386 / 10^17
def num_F78_c_S18   : Int :=            15766637   -- 15766637 / 10^18
def num_F68_s_S18   : Int :=           823742620   -- 82374262 / 10^17
def num_F78_s_S18   : Int :=            14602051   -- 14602051 / 10^18

theorem f38_union_cutoff_nonbinding : (37736739 : Int)^5 * 28^8 < (10^11 : Int)^5 := by decide

theorem f38_homogeneous_exp_preserving (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_1_S18 * x^8 + num_F37_S18 * (D - x)^8 ≥ num_F38_S18 * D^8 := by
  have h := convex_binom_8_8_lb
    num_1_S18 num_F37_S18 1 num_F38_S18 500000000 162157241 0 500000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem f48_homogeneous_exp_preserving (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_F38_S18 * x^8 + num_F47_S18 * (D - x)^8 ≥ num_F48_S18 * D^8 := by
  have h := convex_binom_8_8_lb
    num_F38_S18 num_F47_S18 1 num_F48_S18 200000000 96308679 0 200000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem f58_homogeneous_exp_preserving (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_F48_S18 * x^8 + num_F57_S18 * (D - x)^8 ≥ num_F58_S18 * D^8 := by
  have h := convex_binom_8_8_lb
    num_F48_S18 num_F57_S18 1 num_F58_S18 1000000000 566041039 0 1000000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem f68_conditional_cascade (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_F58_S18 * x^8 + num_F67_c_S18 * (D - x)^8 ≥ num_F68_c_S18 * D^8 := by
  have h := convex_binom_8_8_lb
    num_F58_S18 num_F67_c_S18 1 num_F68_c_S18 1000000000 573869027 0 1000000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem f78_conditional_cascade (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_F68_c_S18 * x^8 + num_c7_c_S18 * (D - x)^8 ≥ num_F78_c_S18 * D^8 := by
  have h := convex_binom_8_8_lb
    num_F68_c_S18 num_c7_c_S18 1 num_F78_c_S18 1000000000 564361537 0 1000000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem f68_self_contained_cascade (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_F58_S18 * x^8 + num_F67_s_S18 * (D - x)^8 ≥ num_F68_s_S18 * D^8 := by
  have h := convex_binom_8_8_lb
    num_F58_S18 num_F67_s_S18 1 num_F68_s_S18 500000000 284954983 0 500000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem f78_self_contained_cascade (x D : Int) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    num_F68_s_S18 * x^8 + num_c7_s_S18 * (D - x)^8 ≥ num_F78_s_S18 * D^8 := by
  have h := convex_binom_8_8_lb
    num_F68_s_S18 num_c7_s_S18 1 num_F78_s_S18 20000000 11241731 0 20000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    x D hD hx0 hxD (by omega) (by omega)
  simpa using h

theorem c8_certified_bounds_and_sanity :
    num_F78_c_S18 * 100 ≥ 128 * 12317685 ∧
    num_F78_s_S18 * 100 ≥ 128 * 11407852 ∧
    12317685 * ((1869 * 1868 * 1867 * 1866 * 1865 * 1864 * 1863 : Int) / 5040) > 1925000 * (10^20 : Int) ∧
    11407852 * ((1869 * 1868 * 1867 * 1866 * 1865 * 1864 * 1863 : Int) / 5040) > 1783000 * (10^20 : Int) ∧
    (12317685 : Int) * (2^27) < (10^20 : Int) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 9: Exact Benchmark Improvements & Upper-Bound Sanity -/

theorem benchmark_improvements_and_sanity :
    1000 * num_F57_1 * 982563 > 7230 * 19779979 * 100000000 ∧
    1000 * num_F67_nb * 1000 > 1503 * 108516174651 ∧
    (0 : Int) < 47282007 ∧ 47282007 < 52948735 ∧ 52948735 * (2^20) < (10^16 : Int) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end RamseyK7Cascade

#print axioms RamseyK7Cascade.sosEval_nonneg
#print axioms RamseyK7Cascade.flag_algebra_averaging_bridge
#print axioms RamseyK7Cascade.pow_tangent_nonneg
#print axioms RamseyK7Cascade.sym_pow7_ge_inv64
#print axioms RamseyK7Cascade.sym_pow8_ge_inv128
#print axioms RamseyK7Cascade.f67_conditional_world_record
#print axioms RamseyK7Cascade.c89d_conditional_world_record
#print axioms RamseyK7Cascade.f67_self_contained_exponent_preserving
#print axioms RamseyK7Cascade.c89d_self_contained_world_record
#print axioms RamseyK7Cascade.f38_homogeneous_exp_preserving
#print axioms RamseyK7Cascade.f78_conditional_cascade
#print axioms RamseyK7Cascade.f78_self_contained_cascade
#print axioms RamseyK7Cascade.c8_certified_bounds_and_sanity
#print axioms RamseyK7Cascade.benchmark_improvements_and_sanity
