/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DytBoNT.Defs
public import DytBoNT.Certs
import DytBoNT.Farkas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# DytBoNT.Verify

Pure integer/boolean certificate checkers and their machine-checked soundness theorems
bridging exact integer-scaled certificates in `DytBoNT.Certs` to `ℚ` propositions in
`DytBoNT.Defs`. All concrete evaluations use pure kernel `decide` (zero `native_decide`,
zero `Float`, zero `Rat.gcd` normalization during reduction).
-/

@[expose] public section

namespace DytBoNT.Verify

open DytBoNT
open DytBoNT.Certs

/-! ### 1. Pure integer/boolean primitives and `Fin` reflection -/

private lemma intQ_nonneg {x : Int} (h : 0 ≤ x) : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast h

def allFinBool : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allFinBool k p && p k

lemma allFinBool_sound {n : Nat} {p : Nat → Bool} (h : allFinBool n p = true) :
    ∀ i : Fin n, p i.1 = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allFinBool, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.1 < k
    · exact ih h.1 ⟨i.1, hi⟩
    · have heq : i.1 = k := by omega
      rw [heq]; exact h.2

def dotIntN : Nat → List Int → List Int → Int
  | 0, _, _ => 0
  | k + 1, c, v => dotIntN k c v + c.getD k 0 * v.getD k 0

def sumIntN : Nat → List Int → Int
  | 0, _ => 0
  | k + 1, v => sumIntN k v + v.getD k 0

def colList (M : List (List Int)) (col : Nat) : List Int :=
  (List.range 6).map (fun r => (M.getD r []).getD col 0)

def dotCol6 (y : List Int) (M : List (List Int)) (col : Nat) : Int :=
  dotIntN 6 y (colList M col)

def addList6 (a b : List Int) : List Int :=
  (List.range 6).map (fun r => a.getD r 0 + b.getD r 0)

def nuAt (S : List Nat) (nu : List Int) (i : Nat) : Int :=
  match S, nu with
  | [], _ => 0
  | _, [] => 0
  | s :: ss, v :: vs => if i == s then v else nuAt ss vs i

lemma nuAt_eq_zero_of_not_mem (S : List Nat) (nu : List Int) (i : Nat) (h : i ∉ S) :
    nuAt S nu i = 0 := by
  induction S generalizing nu with
  | nil => simp [nuAt]
  | cons s ss ih =>
    cases nu with
    | nil => simp [nuAt]
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      have hne : (i == s) = false := beq_false_of_ne h.1
      simp [nuAt, hne, ih vs h.2]

lemma dotIntN_cast_eq_sum (n : Nat) (c v : List Int) :
    (dotIntN n c v : ℚ) = ∑ i : Fin n, (c.getD i.1 0 : ℚ) * (v.getD i.1 0 : ℚ) := by
  induction n with
  | zero => simp [dotIntN]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [dotIntN, Int.cast_add, Int.cast_mul, ih, Fin.val_castSucc, Fin.val_last]

lemma sumIntN_cast_eq_sum (n : Nat) (v : List Int) :
    (sumIntN n v : ℚ) = ∑ i : Fin n, (v.getD i.1 0 : ℚ) := by
  induction n with
  | zero => simp [sumIntN]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [sumIntN, Int.cast_add, ih, Fin.val_castSucc, Fin.val_last]

lemma dotCol6_cast_eq_sum (y : List Int) (M : List (List Int)) (col : Nat) :
    (dotCol6 y M col : ℚ) = ∑ r : Fin 6, (y.getD r.1 0 : ℚ) * ((M.getD r.1 []).getD col 0 : ℚ) := by
  unfold dotCol6
  rw [dotIntN_cast_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : r.1 < 6 := r.2
  simp [colList, List.getD_eq_getElem?_getD, hr]

lemma dotIntN_addList6 (y1 y2 tau : List Int) :
    (dotIntN 6 (addList6 y1 y2) tau : ℚ) =
    ∑ r : Fin 6, ((y1.getD r.1 0 : ℚ) + (y2.getD r.1 0 : ℚ)) * (tau.getD r.1 0 : ℚ) := by
  rw [dotIntN_cast_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : r.1 < 6 := r.2
  simp [addList6, List.getD_eq_getElem?_getD, hr]

/-! ### 2. `RatVec` decoding and feasibility checker -/

def toFun (v : RatVec) (i : Fin 28) : ℚ :=
  (v.nums.getD i.1 0 : ℚ) / (v.denom : ℚ)

lemma dotQ_toFun (c : List Int) (v : RatVec) :
    dotQ c (toFun v) = (dotIntN 28 c v.nums : ℚ) / (v.denom : ℚ) := by
  unfold dotQ toFun
  rw [dotIntN_cast_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

def checkFeasibleInt (M : List (List Int)) (tau F : List Int) (eCap : Int)
    (v : RatVec) (checkEffort : Bool) : Bool :=
  (0 < v.denom) &&
  allFinBool 28 (fun i => decide (0 ≤ v.nums.getD i 0) && decide (v.nums.getD i 0 ≤ (v.denom : Int))) &&
  allFinBool 6 (fun r => decide (dotIntN 28 (M.getD r []) v.nums = tau.getD r 0 * (v.denom : Int))) &&
  (!checkEffort || decide (dotIntN 28 F v.nums ≤ eCap * (v.denom : Int)))

lemma checkFeasibleInt_uncon_sound {M : List (List Int)} {tau F : List Int} {eCap : Int}
    {v : RatVec} {ce : Bool} (h : checkFeasibleInt M tau F eCap v ce = true) :
    FeasibleUncon M tau (toFun v) := by
  simp only [checkFeasibleInt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hden, hbox⟩, hrow⟩, _⟩ := h
  have hdenQ : (0 : ℚ) < (v.denom : ℚ) := Nat.cast_pos.mpr hden
  have hdenNe : (v.denom : ℚ) ≠ 0 := ne_of_gt hdenQ
  constructor
  · intro i
    have hi := allFinBool_sound hbox i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    unfold toFun
    constructor
    · exact div_nonneg (intQ_nonneg hi.1) (le_of_lt hdenQ)
    · rw [div_le_one hdenQ]
      exact_mod_cast hi.2
  · intro r
    have hr := allFinBool_sound hrow r
    simp only [decide_eq_true_eq] at hr
    rw [dotQ_toFun, div_eq_iff hdenNe]
    exact_mod_cast hr

lemma checkFeasibleInt_act_sound {M : List (List Int)} {tau F : List Int} {eCap : Int}
    {v : RatVec} (h : checkFeasibleInt M tau F eCap v true = true) :
    FeasibleAct M tau F eCap (toFun v) := by
  refine ⟨checkFeasibleInt_uncon_sound h, ?_⟩
  simp only [checkFeasibleInt, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  have hdenQ : (0 : ℚ) < (v.denom : ℚ) := Nat.cast_pos.mpr h.1.1.1
  rw [dotQ_toFun, div_le_iff₀ hdenQ]
  exact_mod_cast h.2

def checkAgreeInt (S : List Nat) (v1 v2 : RatVec) : Bool :=
  (0 < v1.denom) && (0 < v2.denom) &&
  S.all (fun i => decide (v1.nums.getD i 0 * (v2.denom : Int) = v2.nums.getD i 0 * (v1.denom : Int)))

lemma checkAgreeInt_sound {S : List Nat} {v1 v2 : RatVec} (h : checkAgreeInt S v1 v2 = true) :
    AgreeOn S (toFun v1) (toFun v2) := by
  simp only [checkAgreeInt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hd1 : (v1.denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.1.1)
  have hd2 : (v2.denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.1.2)
  intro i hi
  have heq := h.2 i.1 hi
  unfold toFun
  rw [div_eq_div_iff hd1 hd2]
  exact_mod_cast heq

def checkGapGeInt (w : List Int) (j : Nat) (v1 v2 : RatVec) (lb : Int) : Bool :=
  (0 < v1.denom) && (0 < v2.denom) &&
  decide (w.getD j 0 * (v1.nums.getD j 0 * (v2.denom : Int) - v2.nums.getD j 0 * (v1.denom : Int)) ≥
    lb * (v1.denom : Int) * (v2.denom : Int))

lemma checkGapGeInt_sound {w : List Int} {j : Fin 28} {v1 v2 : RatVec} {lb : Int}
    (h : checkGapGeInt w j.1 v1 v2 lb = true) :
    (w.getD j.1 0 : ℚ) * (toFun v1 j - toFun v2 j) ≥ (lb : ℚ) := by
  simp only [checkGapGeInt, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd1 : (0 : ℚ) < (v1.denom : ℚ) := Nat.cast_pos.mpr h.1.1
  have hd2 : (0 : ℚ) < (v2.denom : ℚ) := Nat.cast_pos.mpr h.1.2
  have hprod : (0 : ℚ) < (v1.denom : ℚ) * (v2.denom : ℚ) := mul_pos hd1 hd2
  unfold toFun
  have hrew : (w.getD j.1 0 : ℚ) * ((v1.nums.getD j.1 0 : ℚ) / (v1.denom : ℚ) -
      (v2.nums.getD j.1 0 : ℚ) / (v2.denom : ℚ)) =
      ((w.getD j.1 0 : ℚ) * ((v1.nums.getD j.1 0 : ℚ) * (v2.denom : ℚ) -
        (v2.nums.getD j.1 0 : ℚ) * (v1.denom : ℚ))) / ((v1.denom : ℚ) * (v2.denom : ℚ)) := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
  rw [ge_iff_le, hrew, le_div_iff₀ hprod]
  have hq : ((lb : ℚ) * (v1.denom : ℚ) * (v2.denom : ℚ)) ≤
      (w.getD j.1 0 : ℚ) * ((v1.nums.getD j.1 0 : ℚ) * (v2.denom : ℚ) -
        (v2.nums.getD j.1 0 : ℚ) * (v1.denom : ℚ)) := by
    exact_mod_cast h.2
  linarith

/-! ### 3. Single-state Farkas dual checker (Theorem 5) -/

def checkSingleDualInt (M : List (List Int)) (tau F : List Int) (eCap : Int)
    (c : SingleDualCert) (bndNum bndDen : Int) : Bool :=
  (0 < c.denom) && decide (0 < bndDen) && decide (0 ≤ c.lam) &&
  allFinBool 28 (fun i => decide (0 ≤ c.mu.getD i 0)) &&
  allFinBool 28 (fun i =>
    let ci : Int := if i == c.idx then (if c.isMax then (c.denom : Int) else -(c.denom : Int)) else 0
    decide (ci ≤ dotCol6 c.y M i + c.lam * F.getD i 0 + c.mu.getD i 0)) &&
  (let rhs := dotIntN 6 c.y tau + c.lam * eCap + sumIntN 28 c.mu
   if c.isMax then decide (rhs * bndDen ≤ bndNum * (c.denom : Int))
   else decide (bndNum * (c.denom : Int) ≤ (-rhs) * bndDen))

lemma checkSingleDualInt_max_sound {M : List (List Int)} {tau F : List Int} {eCap : Int}
    {c : SingleDualCert} {j : Fin 28} {bndNum bndDen : Int}
    (hidx : c.idx = j.1) (hmax : c.isMax = true)
    (h : checkSingleDualInt M tau F eCap c bndNum bndDen = true)
    {a : Fin 28 → ℚ} (ha : FeasibleAct M tau F eCap a) :
    a j ≤ (bndNum : ℚ) / (bndDen : ℚ) := by
  simp only [checkSingleDualInt, hmax, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hden, hbden⟩, hlam⟩, hmu⟩, hcol⟩, hrhs⟩ := h
  have hDpos : (0 : ℚ) < (c.denom : ℚ) := Nat.cast_pos.mpr hden
  have hBpos : (0 : ℚ) < (bndDen : ℚ) := Int.cast_pos.mpr hbden
  let yQ : Fin 6 → ℚ := fun r => (c.y.getD r.1 0 : ℚ) / (c.denom : ℚ)
  let lamQ : ℚ := (c.lam : ℚ) / (c.denom : ℚ)
  let muQ : Fin 28 → ℚ := fun i => (c.mu.getD i.1 0 : ℚ) / (c.denom : ℚ)
  let cQ : Fin 28 → ℚ := fun i => if i = j then 1 else 0
  have h1 := lp_farkas_identifiability_soundness.1
    (fun r i => ((M.getD r.1 []).getD i.1 0 : ℚ))
    (fun i => (F.getD i.1 0 : ℚ)) cQ (fun r => (tau.getD r.1 0 : ℚ)) (eCap : ℚ)
    yQ lamQ muQ
    (div_nonneg (intQ_nonneg hlam) (le_of_lt hDpos))
    (fun i => div_nonneg (intQ_nonneg (by simpa using allFinBool_sound hmu i)) (le_of_lt hDpos))
    (fun i => by
      have hi := allFinBool_sound hcol i
      simp only [decide_eq_true_eq] at hi
      have hbeq : (i.1 == c.idx) = decide (i = j) := by
        rw [hidx]; cases h : decide (i = j)
        · simp [Fin.ext_iff] at h; exact beq_false_of_ne h
        · simp [Fin.ext_iff] at h; simp [h]
      have hlhs : (∑ r : Fin 6, yQ r * ((M.getD r.1 []).getD i.1 0 : ℚ)) +
          lamQ * (F.getD i.1 0 : ℚ) + muQ i =
          ((dotCol6 c.y M i.1 : ℚ) + (c.lam : ℚ) * (F.getD i.1 0 : ℚ) + (c.mu.getD i.1 0 : ℚ)) /
            (c.denom : ℚ) := by
        rw [dotCol6_cast_eq_sum]
        simp only [yQ, lamQ, muQ, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
      rw [hlhs, le_div_iff₀ hDpos]
      by_cases hij : i = j
      · subst hij
        simp only [cQ, ↓reduceIte, one_mul]
        have htr : (i.1 == c.idx) = true := by simp [hidx]
        rw [htr] at hi; simp only [↓reduceIte] at hi
        exact_mod_cast hi
      · simp only [cQ, hij, ↓reduceIte, zero_mul]
        have hfl : (i.1 == c.idx) = false := beq_false_of_ne (fun he => hij (Fin.ext (by omega)))
        rw [hfl] at hi; simp only [Bool.false_eq_true, ↓reduceIte] at hi
        exact_mod_cast hi)
    a ha.1.1 ha.1.2 ha.2
  have hsum_c : (∑ i : Fin 28, cQ i * a i) = a j := by
    simp [cQ]
  rw [hsum_c] at h1
  have hrhs_eq : (∑ r : Fin 6, yQ r * (tau.getD r.1 0 : ℚ)) + lamQ * (eCap : ℚ) + ∑ i : Fin 28, muQ i =
      ((dotIntN 6 c.y tau : ℚ) + (c.lam : ℚ) * (eCap : ℚ) + (sumIntN 28 c.mu : ℚ)) / (c.denom : ℚ) := by
    rw [dotIntN_cast_eq_sum, sumIntN_cast_eq_sum]
    simp only [yQ, lamQ, muQ, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
  rw [hrhs_eq] at h1
  have hrhs_le : ((dotIntN 6 c.y tau : ℚ) + (c.lam : ℚ) * (eCap : ℚ) + (sumIntN 28 c.mu : ℚ)) /
      (c.denom : ℚ) ≤ (bndNum : ℚ) / (bndDen : ℚ) := by
    rw [div_le_div_iff₀ hDpos hBpos]
    exact_mod_cast hrhs
  exact le_trans h1 hrhs_le

lemma checkSingleDualInt_min_sound {M : List (List Int)} {tau F : List Int} {eCap : Int}
    {c : SingleDualCert} {j : Fin 28} {bndNum bndDen : Int}
    (hidx : c.idx = j.1) (hmin : c.isMax = false)
    (h : checkSingleDualInt M tau F eCap c bndNum bndDen = true)
    {a : Fin 28 → ℚ} (ha : FeasibleAct M tau F eCap a) :
    a j ≥ (bndNum : ℚ) / (bndDen : ℚ) := by
  simp only [checkSingleDualInt, hmin, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hden, hbden⟩, hlam⟩, hmu⟩, hcol⟩, hrhs⟩ := h
  have hDpos : (0 : ℚ) < (c.denom : ℚ) := Nat.cast_pos.mpr hden
  have hBpos : (0 : ℚ) < (bndDen : ℚ) := Int.cast_pos.mpr hbden
  let yQ : Fin 6 → ℚ := fun r => (c.y.getD r.1 0 : ℚ) / (c.denom : ℚ)
  let lamQ : ℚ := (c.lam : ℚ) / (c.denom : ℚ)
  let muQ : Fin 28 → ℚ := fun i => (c.mu.getD i.1 0 : ℚ) / (c.denom : ℚ)
  let cQ : Fin 28 → ℚ := fun i => if i = j then -1 else 0
  have h1 := lp_farkas_identifiability_soundness.1
    (fun r i => ((M.getD r.1 []).getD i.1 0 : ℚ))
    (fun i => (F.getD i.1 0 : ℚ)) cQ (fun r => (tau.getD r.1 0 : ℚ)) (eCap : ℚ)
    yQ lamQ muQ
    (div_nonneg (intQ_nonneg hlam) (le_of_lt hDpos))
    (fun i => div_nonneg (intQ_nonneg (by simpa using allFinBool_sound hmu i)) (le_of_lt hDpos))
    (fun i => by
      have hi := allFinBool_sound hcol i
      simp only [decide_eq_true_eq] at hi
      have hlhs : (∑ r : Fin 6, yQ r * ((M.getD r.1 []).getD i.1 0 : ℚ)) +
          lamQ * (F.getD i.1 0 : ℚ) + muQ i =
          ((dotCol6 c.y M i.1 : ℚ) + (c.lam : ℚ) * (F.getD i.1 0 : ℚ) + (c.mu.getD i.1 0 : ℚ)) /
            (c.denom : ℚ) := by
        rw [dotCol6_cast_eq_sum]
        simp only [yQ, lamQ, muQ, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
      rw [hlhs, le_div_iff₀ hDpos]
      by_cases hij : i = j
      · subst hij
        simp only [cQ, ↓reduceIte, neg_one_mul]
        have htr : (i.1 == c.idx) = true := by simp [hidx]
        rw [htr] at hi; simp only [↓reduceIte] at hi
        exact_mod_cast hi
      · simp only [cQ, hij, ↓reduceIte, zero_mul]
        have hfl : (i.1 == c.idx) = false := beq_false_of_ne (fun he => hij (Fin.ext (by omega)))
        rw [hfl] at hi; simp only [Bool.false_eq_true, ↓reduceIte] at hi
        exact_mod_cast hi)
    a ha.1.1 ha.1.2 ha.2
  have hsum_c : (∑ i : Fin 28, cQ i * a i) = -a j := by
    simp [cQ]
  rw [hsum_c] at h1
  have hrhs_eq : (∑ r : Fin 6, yQ r * (tau.getD r.1 0 : ℚ)) + lamQ * (eCap : ℚ) + ∑ i : Fin 28, muQ i =
      ((dotIntN 6 c.y tau : ℚ) + (c.lam : ℚ) * (eCap : ℚ) + (sumIntN 28 c.mu : ℚ)) / (c.denom : ℚ) := by
    rw [dotIntN_cast_eq_sum, sumIntN_cast_eq_sum]
    simp only [yQ, lamQ, muQ, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
  rw [hrhs_eq] at h1
  have hrhs_ge : (bndNum : ℚ) / (bndDen : ℚ) ≤
      -(((dotIntN 6 c.y tau : ℚ) + (c.lam : ℚ) * (eCap : ℚ) + (sumIntN 28 c.mu : ℚ)) / (c.denom : ℚ)) := by
    rw [← neg_div, div_le_div_iff₀ hBpos hDpos]
    exact_mod_cast hrhs
  linarith

/-! ### 4. Pairwise post-EMG dual checker (Theorems 7a and 8a) -/

def checkOnePairDual (M : List (List Int)) (tau F w : List Int) (eCap : Int)
    (S : List Nat) (ub : Int) (j : Nat) (c : PairDualCert) : Bool :=
  if j ∈ S then decide (0 ≤ ub)
  else
    decide (c.j = j) && (0 < c.denom) && decide (0 ≤ c.lam1) && decide (0 ≤ c.lam2) &&
    allFinBool 28 (fun i => decide (0 ≤ c.mu1.getD i 0) && decide (0 ≤ c.mu2.getD i 0)) &&
    allFinBool 28 (fun i =>
      let c1 : Int := if i == j then w.getD j 0 * (c.denom : Int) else 0
      let c2 : Int := if i == j then -(w.getD j 0 * (c.denom : Int)) else 0
      let nui : Int := nuAt S c.nu i
      decide (c1 ≤ dotCol6 c.y1 M i + c.lam1 * F.getD i 0 + nui + c.mu1.getD i 0) &&
      decide (c2 ≤ dotCol6 c.y2 M i + c.lam2 * F.getD i 0 - nui + c.mu2.getD i 0)) &&
    decide (dotIntN 6 (addList6 c.y1 c.y2) tau + (c.lam1 + c.lam2) * eCap +
      sumIntN 28 c.mu1 + sumIntN 28 c.mu2 ≤ ub * (c.denom : Int))

def checkAllPairDuals (M : List (List Int)) (tau F w : List Int) (eCap : Int)
    (S : List Nat) (ub : Int) (duals : List PairDualCert) : Bool :=
  allFinBool 28 (fun j =>
    match duals[j]? with
    | none => false
    | some c => checkOnePairDual M tau F w eCap S ub j c)

lemma checkAllPairDuals_sound {M : List (List Int)} {tau F w : List Int} {eCap ub : Int}
    {S : List Nat} {duals : List PairDualCert}
    (h : checkAllPairDuals M tau F w eCap S ub duals = true)
    {a1 a2 : Fin 28 → ℚ}
    (ha1 : FeasibleAct M tau F eCap a1) (ha2 : FeasibleAct M tau F eCap a2)
    (hS : AgreeOn S a1 a2) (j : Fin 28) :
    (w.getD j.1 0 : ℚ) * (a1 j - a2 j) ≤ (ub : ℚ) := by
  have hj := allFinBool_sound h j
  cases hget : duals[j.1]? with
  | none => simp [hget] at hj
  | some c =>
    rw [hget] at hj
    unfold checkOnePairDual at hj
    by_cases hmem : j.1 ∈ S
    · simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hj
      rw [hS j hmem, sub_self, mul_zero]
      exact_mod_cast hj
    · simp only [hmem, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨⟨⟨⟨⟨⟨_, hden⟩, hl1⟩, hl2⟩, hmu⟩, hcol⟩, hrhs⟩ := hj
      have hDpos : (0 : ℚ) < (c.denom : ℚ) := Nat.cast_pos.mpr hden
      let y1Q : Fin 6 → ℚ := fun r => (c.y1.getD r.1 0 : ℚ) / (c.denom : ℚ)
      let y2Q : Fin 6 → ℚ := fun r => (c.y2.getD r.1 0 : ℚ) / (c.denom : ℚ)
      let l1Q : ℚ := (c.lam1 : ℚ) / (c.denom : ℚ)
      let l2Q : ℚ := (c.lam2 : ℚ) / (c.denom : ℚ)
      let nuQ : Fin 28 → ℚ := fun i => (nuAt S c.nu i.1 : ℚ) / (c.denom : ℚ)
      let m1Q : Fin 28 → ℚ := fun i => (c.mu1.getD i.1 0 : ℚ) / (c.denom : ℚ)
      let m2Q : Fin 28 → ℚ := fun i => (c.mu2.getD i.1 0 : ℚ) / (c.denom : ℚ)
      let c1Q : Fin 28 → ℚ := fun i => if i = j then (w.getD j.1 0 : ℚ) else 0
      let c2Q : Fin 28 → ℚ := fun i => if i = j then -(w.getD j.1 0 : ℚ) else 0
      have hpair := lp_farkas_identifiability_soundness.2
        (fun r i => ((M.getD r.1 []).getD i.1 0 : ℚ))
        (fun i => (F.getD i.1 0 : ℚ)) c1Q c2Q (fun r => (tau.getD r.1 0 : ℚ)) (eCap : ℚ)
        (fun i => i.1 ∈ S) y1Q y2Q l1Q l2Q nuQ m1Q m2Q
        (div_nonneg (intQ_nonneg hl1) (le_of_lt hDpos))
        (div_nonneg (intQ_nonneg hl2) (le_of_lt hDpos))
        (fun i => div_nonneg (intQ_nonneg (by have hi := allFinBool_sound hmu i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1)) (le_of_lt hDpos))
        (fun i => div_nonneg (intQ_nonneg (by have hi := allFinBool_sound hmu i; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.2)) (le_of_lt hDpos))
        (fun i hnot => by simp [nuQ, nuAt_eq_zero_of_not_mem S c.nu i.1 hnot])
        (fun i => by
          have hi := allFinBool_sound hcol i
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          have hlhs : (∑ r : Fin 6, y1Q r * ((M.getD r.1 []).getD i.1 0 : ℚ)) +
              l1Q * (F.getD i.1 0 : ℚ) + nuQ i + m1Q i =
              ((dotCol6 c.y1 M i.1 : ℚ) + (c.lam1 : ℚ) * (F.getD i.1 0 : ℚ) +
                (nuAt S c.nu i.1 : ℚ) + (c.mu1.getD i.1 0 : ℚ)) / (c.denom : ℚ) := by
            rw [dotCol6_cast_eq_sum]
            simp only [y1Q, l1Q, nuQ, m1Q, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
          rw [hlhs, le_div_iff₀ hDpos]
          by_cases hij : i = j
          · subst hij; simp only [c1Q, ↓reduceIte]
            have htr : (i.1 == i.1) = true := by simp
            have hi1 := hi.1; rw [htr] at hi1; simp only [↓reduceIte] at hi1
            exact_mod_cast hi1
          · simp only [c1Q, hij, ↓reduceIte, zero_mul]
            have hfl : (i.1 == j.1) = false := beq_false_of_ne (fun he => hij (Fin.ext he))
            have hi1 := hi.1; rw [hfl] at hi1; simp only [Bool.false_eq_true, ↓reduceIte] at hi1
            exact_mod_cast hi1)
        (fun i => by
          have hi := allFinBool_sound hcol i
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          have hlhs : (∑ r : Fin 6, y2Q r * ((M.getD r.1 []).getD i.1 0 : ℚ)) +
              l2Q * (F.getD i.1 0 : ℚ) - nuQ i + m2Q i =
              ((dotCol6 c.y2 M i.1 : ℚ) + (c.lam2 : ℚ) * (F.getD i.1 0 : ℚ) -
                (nuAt S c.nu i.1 : ℚ) + (c.mu2.getD i.1 0 : ℚ)) / (c.denom : ℚ) := by
            rw [dotCol6_cast_eq_sum]
            simp only [y2Q, l2Q, nuQ, m2Q, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div, ← sub_div]
          rw [hlhs, le_div_iff₀ hDpos]
          by_cases hij : i = j
          · subst hij; simp only [c2Q, ↓reduceIte]
            have htr : (i.1 == i.1) = true := by simp
            have hi2 := hi.2; rw [htr] at hi2; simp only [↓reduceIte] at hi2
            have : -(w.getD i.1 0 : ℚ) * (c.denom : ℚ) = -((w.getD i.1 0 : ℚ) * (c.denom : ℚ)) := by ring
            rw [this]
            exact_mod_cast hi2
          · simp only [c2Q, hij, ↓reduceIte, zero_mul]
            have hfl : (i.1 == j.1) = false := beq_false_of_ne (fun he => hij (Fin.ext he))
            have hi2 := hi.2; rw [hfl] at hi2; simp only [Bool.false_eq_true, ↓reduceIte] at hi2
            exact_mod_cast hi2)
        a1 a2 ha1.1.1 ha2.1.1 ha1.1.2 ha2.1.2 ha1.2 ha2.2 hS
      have hobj : (∑ i : Fin 28, c1Q i * a1 i) + (∑ i : Fin 28, c2Q i * a2 i) =
          (w.getD j.1 0 : ℚ) * (a1 j - a2 j) := by
        simp only [c1Q, c2Q, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hobj] at hpair
      have hrhs_eq : (∑ r : Fin 6, (y1Q r + y2Q r) * (tau.getD r.1 0 : ℚ)) +
          (l1Q + l2Q) * (eCap : ℚ) + (∑ i : Fin 28, (m1Q i + m2Q i)) =
          ((dotIntN 6 (addList6 c.y1 c.y2) tau : ℚ) + ((c.lam1 : ℚ) + (c.lam2 : ℚ)) * (eCap : ℚ) +
            (sumIntN 28 c.mu1 : ℚ) + (sumIntN 28 c.mu2 : ℚ)) / (c.denom : ℚ) := by
        rw [dotIntN_addList6, sumIntN_cast_eq_sum, sumIntN_cast_eq_sum]
        simp only [y1Q, y2Q, l1Q, l2Q, m1Q, m2Q, ← add_div, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_add_distrib]
        ring
      rw [hrhs_eq] at hpair
      have hrhs_le : ((dotIntN 6 (addList6 c.y1 c.y2) tau : ℚ) + ((c.lam1 : ℚ) + (c.lam2 : ℚ)) * (eCap : ℚ) +
          (sumIntN 28 c.mu1 : ℚ) + (sumIntN 28 c.mu2 : ℚ)) / (c.denom : ℚ) ≤ (ub : ℚ) := by
        rw [div_le_iff₀ hDpos]
        exact_mod_cast hrhs
      exact le_trans hpair hrhs_le

/-! ### 5. Hitting-set core checker for `k ≤ 2` global lower bound (Theorem 7b) -/

def checkWitnessCoreK2 (M : List (List Int)) (tau F w : List Int) (eCap lb : Int)
    (E : List Nat) (core : List PairWitnessCert) : Bool :=
  core.all (fun pw =>
    decide (pw.j < 28) &&
    checkFeasibleInt M tau F eCap pw.a1 true &&
    checkFeasibleInt M tau F eCap pw.a2 true &&
    checkGapGeInt w pw.j pw.a1 pw.a2 lb &&
    checkAgreeInt (E.filter (fun i => !(i ∈ pw.supp))) pw.a1 pw.a2) &&
  (match E with
   | [] => false
   | _ :: _ =>
     E.all (fun s1 => E.all (fun s2 =>
       core.any (fun pw => !(s1 ∈ pw.supp) && !(s2 ∈ pw.supp)))))

lemma checkWitnessCoreK2_sound {M : List (List Int)} {tau F w : List Int} {eCap lb : Int}
    {E : List Nat} {core : List PairWitnessCert}
    (h : checkWitnessCoreK2 M tau F w eCap lb E core = true) :
    ∀ S : Finset (Fin 28), (∀ i ∈ S, i.1 ∈ E) → S.card ≤ 2 →
      ∃ j : Fin 28, ∃ a1 a2 : Fin 28 → ℚ,
        FeasibleAct M tau F eCap a1 ∧ FeasibleAct M tau F eCap a2 ∧
        (∀ i ∈ S, a1 i = a2 i) ∧ (w.getD j.1 0 : ℚ) * (a1 j - a2 j) ≥ (lb : ℚ) := by
  simp only [checkWitnessCoreK2, Bool.and_eq_true] at h
  obtain ⟨hcore_all, hcov⟩ := h
  cases E with
  | nil => simp at hcov
  | cons e0 es =>
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hcov
    intro S hSE hcard
    have hpair_exists : ∃ s1 s2 : Nat, s1 ∈ (e0 :: es) ∧ s2 ∈ (e0 :: es) ∧ ∀ i ∈ S, i.1 = s1 ∨ i.1 = s2 := by
      rcases Nat.le_iff_lt_or_eq.mp hcard with hlt | heq2
      · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
        · have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt1)
          exact ⟨e0, e0, by simp, by simp, fun i hi => by simp [h0] at hi⟩
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp heq1
          have hxS : x ∈ S := by rw [hx]; exact Finset.mem_singleton_self x
          exact ⟨x.1, x.1, hSE x hxS, hSE x hxS,
            fun i hi => by rw [hx, Finset.mem_singleton] at hi; left; rw [hi]⟩
      · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp heq2
        have hxS : x ∈ S := by rw [hxy]; exact Finset.mem_insert_self x {y}
        have hyS : y ∈ S := by rw [hxy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        exact ⟨x.1, y.1, hSE x hxS, hSE y hyS,
          fun i hi => by rw [hxy, Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> simp⟩
    obtain ⟨s1, s2, hs1, hs2, hSsub⟩ := hpair_exists
    obtain ⟨pw, hpw_mem, hnot1, hnot2⟩ := hcov s1 hs1 s2 hs2
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcore_all
    obtain ⟨⟨⟨⟨hjlt, hf1⟩, hf2⟩, hgap⟩, hagr⟩ := hcore_all pw hpw_mem
    refine ⟨⟨pw.j, hjlt⟩, toFun pw.a1, toFun pw.a2,
      checkFeasibleInt_act_sound hf1, checkFeasibleInt_act_sound hf2, ?_,
      checkGapGeInt_sound (j := ⟨pw.j, hjlt⟩) hgap⟩
    intro i hiS
    have hiE : i.1 ∈ (e0 :: es) := hSE i hiS
    have hinot : i.1 ∉ pw.supp := by
      rcases hSsub i hiS with h1 | h2
      · rw [h1]; exact hnot1
      · rw [h2]; exact hnot2
    have hfilt : i.1 ∈ (e0 :: es).filter (fun k => !(k ∈ pw.supp)) := by
      rw [List.mem_filter]; exact ⟨hiE, by simp [hinot]⟩
    exact checkAgreeInt_sound hagr i hfilt

/-! ### 6. BoNT safety, equilibrium, and Pareto-wall checkers (Theorems 9 & 10) -/

def toW1000 (wNums : List Int) (i : Fin 28) : ℚ :=
  (wNums.getD i.1 0 : ℚ) / 1000

lemma dotQ_toW1000 (c wNums : List Int) :
    dotQ c (toW1000 wNums) = (dotIntN 28 c wNums : ℚ) / 1000 := by
  unfold dotQ toW1000
  rw [dotIntN_cast_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

def checkPostEquilInt (M : List (List Int)) (tau : List Int) (uN uD : Nat)
    (wNums : List Int) (v : RatVec) : Bool :=
  (0 < v.denom) && (0 < uD) &&
  allFinBool 28 (fun i => decide (0 ≤ wNums.getD i 0) && decide (wNums.getD i 0 < 1000)) &&
  allFinBool 28 (fun i =>
    decide (0 ≤ v.nums.getD i 0) &&
    decide (v.nums.getD i 0 * (uD : Int) * 1000 ≤ (v.denom : Int) * (uN : Int) * (1000 - wNums.getD i 0))) &&
  allFinBool 6 (fun r => decide (dotIntN 28 (M.getD r []) v.nums = tau.getD r 0 * (v.denom : Int)))

lemma checkPostEquilInt_sound {M : List (List Int)} {tau : List Int} {uN uD : Nat}
    {wNums : List Int} {v : RatVec}
    (h : checkPostEquilInt M tau uN uD wNums v = true) :
    PostWeakeningEquil M tau ((uN : ℚ) / (uD : ℚ)) (toW1000 wNums) := by
  simp only [checkPostEquilInt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hden, huD⟩, hw⟩, hv⟩, hrow⟩ := h
  have hDpos : (0 : ℚ) < (v.denom : ℚ) := Nat.cast_pos.mpr hden
  have huDpos : (0 : ℚ) < (uD : ℚ) := Nat.cast_pos.mpr huD
  have hiff := post_weakening_antigravity_and_safety_soundness.1
    (fun (r : Fin 6) (i : Fin 28) => ((M.getD r.1 []).getD i.1 0 : ℚ))
    (fun (r : Fin 6) => (tau.getD r.1 0 : ℚ))
    ((uN : ℚ) / (uD : ℚ)) (toW1000 wNums)
    (fun i => by
      have hi := allFinBool_sound hw i
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      unfold toW1000
      constructor
      · exact div_nonneg (intQ_nonneg hi.1) (by norm_num)
      · rw [div_lt_one (by norm_num : (0 : ℚ) < 1000)]
        exact_mod_cast hi.2)
    (div_nonneg (Nat.cast_nonneg _) (le_of_lt huDpos))
  exact hiff.mp ⟨toFun v,
    (fun i => by
      have hi := allFinBool_sound hv i
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      unfold toFun toW1000
      constructor
      · exact div_nonneg (intQ_nonneg hi.1) (le_of_lt hDpos)
      · have h1m : 1 - (wNums.getD i.1 0 : ℚ) / 1000 = (1000 - (wNums.getD i.1 0 : ℚ)) / 1000 := by ring
        rw [h1m, div_mul_div_comm, div_le_div_iff₀ hDpos (mul_pos huDpos (by norm_num : (0 : ℚ) < 1000))]
        have hq : (v.nums.getD i.1 0 : ℚ) * (uD : ℚ) * 1000 ≤
            (v.denom : ℚ) * (uN : ℚ) * (1000 - (wNums.getD i.1 0 : ℚ)) := by
          exact_mod_cast hi.2
        linarith),
    (fun r => by
      have hr := allFinBool_sound hrow r
      simp only [decide_eq_true_eq] at hr
      have hd : (∑ i : Fin 28, ((M.getD r.1 []).getD i.1 0 : ℚ) * toFun v i) =
          dotQ (M.getD r.1 []) (toFun v) := rfl
      rw [hd, dotQ_toFun, div_eq_iff (ne_of_gt hDpos)]
      exact_mod_cast hr)⟩

def l1Res1000 (R : List (List Int)) (tauExtra wNums : List Int) : Int :=
  (List.range 6).foldl (fun acc r =>
    acc + Int.natAbs (tauExtra.getD r 0 * 1000 - dotIntN 28 (R.getD r []) wNums)) 0

lemma l1Res1000_eq (R : List (List Int)) (tauExtra wNums : List Int) :
    L1Residual R tauExtra (toW1000 wNums) = (l1Res1000 R tauExtra wNums : ℚ) / 1000 := by
  unfold L1Residual l1Res1000
  have hfold : ∀ (l : List Nat) (acc : Int),
      ((l.foldl (fun a r => a + (Int.natAbs (tauExtra.getD r 0 * 1000 - dotIntN 28 (R.getD r []) wNums) : Int)) acc : Int) : ℚ) =
      (acc : ℚ) + (l.map (fun r => |(tauExtra.getD r 0 : ℚ) * 1000 - (dotIntN 28 (R.getD r []) wNums : ℚ)|)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_natCast]
      have habs : ((Int.natAbs (tauExtra.getD x 0 * 1000 - dotIntN 28 (R.getD x []) wNums) : ℕ) : ℚ) =
          |(tauExtra.getD x 0 : ℚ) * 1000 - (dotIntN 28 (R.getD x []) wNums : ℚ)| := by
        have h1 : ((Int.natAbs (tauExtra.getD x 0 * 1000 - dotIntN 28 (R.getD x []) wNums) : ℕ) : ℤ) =
            |tauExtra.getD x 0 * 1000 - dotIntN 28 (R.getD x []) wNums| := Int.natCast_natAbs _
        rw [← Int.cast_natCast, h1, Int.cast_abs]
        push_cast; rfl
      rw [habs]; ring
  rw [hfold (List.range 6) 0, Int.cast_zero, zero_add]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_six]
  simp only [dotQ_toW1000]
  have hterm : ∀ r : Nat, |(tauExtra.getD r 0 : ℚ) - (dotIntN 28 (R.getD r []) wNums : ℚ) / 1000| =
      |(tauExtra.getD r 0 : ℚ) * 1000 - (dotIntN 28 (R.getD r []) wNums : ℚ)| / 1000 := by
    intro r
    have : (tauExtra.getD r 0 : ℚ) - (dotIntN 28 (R.getD r []) wNums : ℚ) / 1000 =
        ((tauExtra.getD r 0 : ℚ) * 1000 - (dotIntN 28 (R.getD r []) wNums : ℚ)) / 1000 := by ring
    rw [this]
    rcases le_total 0 ((tauExtra.getD r 0 : ℚ) * 1000 - (dotIntN 28 (R.getD r []) wNums : ℚ)) with hnn | hnp
    · rw [abs_of_nonneg (div_nonneg hnn (by norm_num)), abs_of_nonneg hnn]
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnp (by norm_num)), abs_of_nonpos hnp, neg_div]
  simp only [hterm]
  have h0 : ((0 : Fin 6) : Nat) = 0 := rfl
  have h1 : ((1 : Fin 6) : Nat) = 1 := rfl
  have h2 : ((2 : Fin 6) : Nat) = 2 := rfl
  have h3 : ((3 : Fin 6) : Nat) = 3 := rfl
  have h4 : ((4 : Fin 6) : Nat) = 4 := rfl
  have h5 : ((5 : Fin 6) : Nat) = 5 := rfl
  rw [h0, h1, h2, h3, h4, h5]
  ring

def countNonzero28 (wNums : List Int) : Nat :=
  (List.range 28).foldl (fun acc i => if wNums.getD i 0 == 0 then acc else acc + 1) 0

lemma sparsity_of_countNonzero28 {wNums : List Int} {K : Nat}
    (h : countNonzero28 wNums ≤ K) : SparsityAtMost K (toW1000 wNums) := by
  unfold SparsityAtMost
  have hcard : (Finset.univ.filter (fun i : Fin 28 => toW1000 wNums i ≠ 0)).card = countNonzero28 wNums := by
    have hiff : ∀ i : Fin 28, (toW1000 wNums i ≠ 0) ↔ (wNums.getD i.1 0 ≠ 0) := by
      intro i; unfold toW1000; simp
    have hfilt : (Finset.univ.filter (fun i : Fin 28 => toW1000 wNums i ≠ 0)) =
        (Finset.univ.filter (fun i : Fin 28 => wNums.getD i.1 0 ≠ 0)) := by
      ext i; simp [hiff]
    rw [hfilt]
    have hfold : ∀ (n : Nat) (acc : Nat),
        ((List.range n).foldl (fun a i => if wNums.getD i 0 == 0 then a else a + 1) acc) =
        acc + (Finset.univ.filter (fun i : Fin n => wNums.getD i.1 0 ≠ 0)).card := by
      intro n
      induction n with
      | zero => intro acc; simp
      | succ k ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => wNums.getD i.1 0 ≠ 0)).card =
            (Finset.univ.filter (fun i : Fin k => wNums.getD i.1 0 ≠ 0)).card +
            if wNums.getD k 0 = 0 then 0 else 1 := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          split_ifs <;> omega
        rw [hsplit]
        by_cases hk : wNums.getD k 0 = 0
        · simp only [hk, beq_self_eq_true, ↓reduceIte, add_zero]
        · have hbeq : (wNums.getD k 0 == 0) = false := beq_false_of_ne hk
          simp only [hbeq, hk, Bool.false_eq_true, ↓reduceIte]; omega
    unfold countNonzero28
    rw [hfold 28 0, zero_add]
  omega

def checkSafeBoNTInt (wNums : List Int) (v0 v1 v2 v3 v4 : RatVec) : Bool :=
  allFinBool 28 (fun i => decide (0 ≤ wNums.getD i 0) && decide (wNums.getD i 0 ≤ 700)) &&
  decide (countNonzero28 wNums ≤ 4) &&
  decide (dotIntN 28 doseCost10 wNums ≤ 1500 * 1000) &&
  decide (dotIntN 28 dysCost10 wNums ≤ 400 * 1000) &&
  decide (4 * (extCapFlexP1.sum * 1000 - dotIntN 28 extCapFlexP1 wNums) ≥ 3 * extCapFlexP1.sum * 1000) &&
  decide (4 * (extCapFlexP2.sum * 1000 - dotIntN 28 extCapFlexP2 wNums) ≥ 3 * extCapFlexP2.sum * 1000) &&
  checkPostEquilInt safetyM0 safetyTau0 safetyUCapNum0 safetyUCapDen0 wNums v0 &&
  checkPostEquilInt safetyM1 safetyTau1 safetyUCapNum1 safetyUCapDen1 wNums v1 &&
  checkPostEquilInt safetyM2 safetyTau2 safetyUCapNum2 safetyUCapDen2 wNums v2 &&
  checkPostEquilInt safetyM3 safetyTau3 safetyUCapNum3 safetyUCapDen3 wNums v3 &&
  checkPostEquilInt safetyM4 safetyTau4 safetyUCapNum4 safetyUCapDen4 wNums v4

private lemma sum_ext_one_sub (ext wNums : List Int) (hlen : ext.length = 28) :
    (∑ i : Fin 28, (ext.getD i.1 0 : ℚ) * (1 - toW1000 wNums i)) =
    ((ext.sum : ℚ) * 1000 - (dotIntN 28 ext wNums : ℚ)) / 1000 := by
  have hsum : (∑ i : Fin 28, (ext.getD i.1 0 : ℚ)) = (ext.sum : ℚ) := by
    have hfold : ∀ (l : List Int), (∑ i : Fin l.length, (l.getD i.1 0 : ℚ)) = (l.sum : ℚ) := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, Fin.sum_univ_succ, List.sum_cons, Int.cast_add]
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ih]
    have h0 := hfold ext
    rw [← h0]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a b _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun _ _ => rfl)
  have h1 : (∑ i : Fin 28, (ext.getD i.1 0 : ℚ) * (1 - toW1000 wNums i)) =
      (∑ i : Fin 28, (ext.getD i.1 0 : ℚ)) - dotQ ext (toW1000 wNums) := by
    unfold dotQ
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [h1, hsum, dotQ_toW1000]
  ring

lemma checkSafeBoNTInt_sound {wNums : List Int} {v0 v1 v2 v3 v4 : RatVec}
    (h : checkSafeBoNTInt wNums v0 v1 v2 v3 v4 = true) :
    CertifiedSafeBoNT (toW1000 wNums) := by
  simp only [checkSafeBoNTInt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hsp⟩, hdose⟩, hdys⟩, hext1⟩, hext2⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩ := h
  refine ⟨?_, sparsity_of_countNonzero28 hsp, ?_, ?_, ?_, ?_,
    checkPostEquilInt_sound hp0, checkPostEquilInt_sound hp1, checkPostEquilInt_sound hp2,
    checkPostEquilInt_sound hp3, checkPostEquilInt_sound hp4⟩
  · intro i
    have hi := allFinBool_sound hw i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    unfold toW1000
    constructor
    · exact div_nonneg (intQ_nonneg hi.1) (by norm_num)
    · rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 1000) (by norm_num : (0 : ℚ) < 10)]
      have hq : (wNums.getD i.1 0 : ℚ) ≤ 700 := by exact_mod_cast hi.2
      linarith
  · rw [dotQ_toW1000, div_le_iff₀ (by norm_num : (0 : ℚ) < 1000)]
    exact_mod_cast hdose
  · rw [dotQ_toW1000, div_le_iff₀ (by norm_num : (0 : ℚ) < 1000)]
    exact_mod_cast hdys
  · rw [sum_ext_one_sub extCapFlexP1 wNums (by decide)]
    rw [ge_iff_le, ← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℚ) < 1000)]
    have hq : 3 * (extCapFlexP1.sum : ℚ) * 1000 ≤
        4 * ((extCapFlexP1.sum : ℚ) * 1000 - (dotIntN 28 extCapFlexP1 wNums : ℚ)) := by
      exact_mod_cast hext1
    linarith
  · rw [sum_ext_one_sub extCapFlexP2 wNums (by decide)]
    rw [ge_iff_le, ← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℚ) < 1000)]
    have hq : 3 * (extCapFlexP2.sum : ℚ) * 1000 ≤
        4 * ((extCapFlexP2.sum : ℚ) * 1000 - (dotIntN 28 extCapFlexP2 wNums : ℚ)) := by
      exact_mod_cast hext2
    linarith

def checkWallDualInt (R : List (List Int)) (tauExtra dys : List Int)
    (G lb : Int) (den : Nat) (u : List Int) (gamma : Int) (beta : List Int) : Bool :=
  (0 < den) && decide (0 ≤ gamma) &&
  allFinBool 6 (fun r => decide (-(den : Int) ≤ u.getD r 0) && decide (u.getD r 0 ≤ (den : Int))) &&
  allFinBool 28 (fun i => decide (0 ≤ beta.getD i 0)) &&
  allFinBool 28 (fun i => decide (dotCol6 u R i ≤ gamma * dys.getD i 0 + beta.getD i 0)) &&
  decide (lb * 10 * (den : Int) ≤
    10 * (dotIntN 6 u tauExtra - gamma * G) - 7 * sumIntN 28 beta)

lemma checkWallDualInt_sound {R : List (List Int)} {tauExtra dys : List Int}
    {G lb : Int} {den : Nat} {u : List Int} {gamma : Int} {beta : List Int}
    (h : checkWallDualInt R tauExtra dys G lb den u gamma beta = true)
    {w : Fin 28 → ℚ} (hw : ∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10)
    (hdys : dotQ dys w ≤ (G : ℚ)) :
    L1Residual R tauExtra w ≥ (lb : ℚ) := by
  simp only [checkWallDualInt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hden, hgam⟩, hu⟩, hbeta⟩, hcol⟩, hlb⟩ := h
  have hDpos : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
  let uQ : Fin 6 → ℚ := fun r => (u.getD r.1 0 : ℚ) / (den : ℚ)
  let gamQ : ℚ := (gamma : ℚ) / (den : ℚ)
  let betaQ : Fin 28 → ℚ := fun i => (beta.getD i.1 0 : ℚ) / (den : ℚ)
  have hwall := post_weakening_antigravity_and_safety_soundness.2
    (fun r i => ((R.getD r.1 []).getD i.1 0 : ℚ))
    (fun r => (tauExtra.getD r.1 0 : ℚ))
    (fun i => (dys.getD i.1 0 : ℚ))
    (G : ℚ) ((7 : ℚ) / 10) uQ gamQ betaQ
    (by norm_num)
    (fun r => by
      have hr := allFinBool_sound hu r
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      constructor
      · rw [le_div_iff₀ hDpos]
        have hq : -(den : ℚ) ≤ (u.getD r.1 0 : ℚ) := by exact_mod_cast hr.1
        linarith
      · rw [div_le_iff₀ hDpos]
        have hq : (u.getD r.1 0 : ℚ) ≤ (den : ℚ) := by exact_mod_cast hr.2
        linarith)
    (div_nonneg (intQ_nonneg hgam) (le_of_lt hDpos))
    (fun i => div_nonneg (intQ_nonneg (by simpa using allFinBool_sound hbeta i)) (le_of_lt hDpos))
    (fun i => by
      have hi := allFinBool_sound hcol i
      simp only [decide_eq_true_eq] at hi
      have hlhs : (∑ r : Fin 6, uQ r * ((R.getD r.1 []).getD i.1 0 : ℚ)) =
          (dotCol6 u R i.1 : ℚ) / (den : ℚ) := by
        rw [dotCol6_cast_eq_sum]; simp only [uQ, div_mul_eq_mul_div, ← Finset.sum_div]
      have hrhs : gamQ * (dys.getD i.1 0 : ℚ) + betaQ i =
          ((gamma : ℚ) * (dys.getD i.1 0 : ℚ) + (beta.getD i.1 0 : ℚ)) / (den : ℚ) := by
        simp only [gamQ, betaQ, div_mul_eq_mul_div, ← add_div]
      rw [hlhs, hrhs, div_le_div_iff_of_pos_right hDpos]
      exact_mod_cast hi)
    w hw hdys
  have hlb_eq : (∑ r : Fin 6, uQ r * (tauExtra.getD r.1 0 : ℚ)) - gamQ * (G : ℚ) -
      ((7 : ℚ) / 10) * (∑ i : Fin 28, betaQ i) =
      (10 * ((dotIntN 6 u tauExtra : ℚ) - (gamma : ℚ) * (G : ℚ)) - 7 * (sumIntN 28 beta : ℚ)) /
        (10 * (den : ℚ)) := by
    rw [dotIntN_cast_eq_sum, sumIntN_cast_eq_sum]
    simp only [uQ, gamQ, betaQ, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [ne_of_gt hDpos]
  rw [hlb_eq] at hwall
  have hlb_ge : (lb : ℚ) ≤ (10 * ((dotIntN 6 u tauExtra : ℚ) - (gamma : ℚ) * (G : ℚ)) -
      7 * (sumIntN 28 beta : ℚ)) / (10 * (den : ℚ)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℚ) < 10) hDpos)]
    have hq : (lb : ℚ) * 10 * (den : ℚ) ≤
        10 * ((dotIntN 6 u tauExtra : ℚ) - (gamma : ℚ) * (G : ℚ)) - 7 * (sumIntN 28 beta : ℚ) := by
      exact_mod_cast hlb
    linarith
  exact le_trans hlb_ge hwall

end DytBoNT.Verify
