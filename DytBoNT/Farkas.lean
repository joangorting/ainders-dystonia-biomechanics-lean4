/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DytBoNT.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# DytBoNT.Farkas

General mathematical foundations (Theorems 1–3) over `ℚ`:
1. `lp_farkas_identifiability_soundness` — soundness of single-state Farkas-style upper-bound
   certificates and pairwise post-observation ambiguity upper-bound certificates over `[0, 1]^n`.
2. `hitting_set_minimax_emg_lower_bound_soundness` — finite witness-pair hitting-set lower bound
   for minimax `k`-sensor placement under idealized exact motor-pool observation.
3. `post_weakening_antigravity_and_safety_soundness` — linearized post-weakening anti-gravity
   equilibrium equivalence and `L1`-residual Pareto-wall upper/lower-bound certificate soundness.
-/

@[expose] public section

namespace DytBoNT

/-- Auxiliary double-sum exchange over finite index types. -/
private lemma sum_swap_mul {m n : Nat} (y : Fin m → ℚ) (M : Fin m → Fin n → ℚ) (a : Fin n → ℚ) :
    (∑ i : Fin n, (∑ r : Fin m, y r * M r i) * a i) =
    ∑ r : Fin m, y r * (∑ i : Fin n, M r i * a i) := by
  calc
    (∑ i : Fin n, (∑ r : Fin m, y r * M r i) * a i)
      = ∑ i : Fin n, ∑ r : Fin m, (y r * M r i) * a i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ r : Fin m, ∑ i : Fin n, (y r * M r i) * a i := Finset.sum_comm
    _ = ∑ r : Fin m, y r * (∑ i : Fin n, M r i * a i) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring

/-- Theorem 1 (General LP/Farkas Identifiability Soundness):
Part (a) certifies any single-state linear bound over the effort-bounded feasible polytope.
Part (b) certifies any pairwise worst-case post-EMG ambiguity bound given sensor agreement on `P`. -/
theorem lp_farkas_identifiability_soundness :
    (∀ {m n : Nat} (M : Fin m → Fin n → ℚ) (F c : Fin n → ℚ) (tau : Fin m → ℚ) (E : ℚ)
       (y : Fin m → ℚ) (lam : ℚ) (mu : Fin n → ℚ),
      0 ≤ lam →
      (∀ i, 0 ≤ mu i) →
      (∀ i, c i ≤ (∑ r, y r * M r i) + lam * F i + mu i) →
      ∀ a : Fin n → ℚ,
        (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
        (∀ r, ∑ i, M r i * a i = tau r) →
        (∑ i, F i * a i) ≤ E →
        (∑ i, c i * a i) ≤ (∑ r, y r * tau r) + lam * E + ∑ i, mu i) ∧
    (∀ {m n : Nat} (M : Fin m → Fin n → ℚ) (F c1 c2 : Fin n → ℚ) (tau : Fin m → ℚ) (E : ℚ)
       (P : Fin n → Prop)
       (y1 y2 : Fin m → ℚ) (lam1 lam2 : ℚ) (nu mu1 mu2 : Fin n → ℚ),
      0 ≤ lam1 → 0 ≤ lam2 →
      (∀ i, 0 ≤ mu1 i) → (∀ i, 0 ≤ mu2 i) →
      (∀ i, ¬ P i → nu i = 0) →
      (∀ i, c1 i ≤ (∑ r, y1 r * M r i) + lam1 * F i + nu i + mu1 i) →
      (∀ i, c2 i ≤ (∑ r, y2 r * M r i) + lam2 * F i - nu i + mu2 i) →
      ∀ a a' : Fin n → ℚ,
        (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
        (∀ i, 0 ≤ a' i ∧ a' i ≤ 1) →
        (∀ r, ∑ i, M r i * a i = tau r) →
        (∀ r, ∑ i, M r i * a' i = tau r) →
        (∑ i, F i * a i) ≤ E →
        (∑ i, F i * a' i) ≤ E →
        (∀ i, P i → a i = a' i) →
        (∑ i, c1 i * a i) + (∑ i, c2 i * a' i) ≤
          (∑ r, (y1 r + y2 r) * tau r) + (lam1 + lam2) * E + ∑ i, (mu1 i + mu2 i)) := by
  constructor
  · intro m n M F c tau E y lam mu hlam hmu hcol a ha hMa hFa
    have h1 : (∑ i : Fin n, c i * a i) ≤
        ∑ i : Fin n, ((∑ r : Fin m, y r * M r i) + lam * F i + mu i) * a i := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (hcol i) (ha i).1
    have hsplit : (∑ i : Fin n, ((∑ r : Fin m, y r * M r i) + lam * F i + mu i) * a i) =
        (∑ i : Fin n, (∑ r : Fin m, y r * M r i) * a i) +
        lam * (∑ i : Fin n, F i * a i) +
        (∑ i : Fin n, mu i * a i) := by
      rw [Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    have hMsum : (∑ i : Fin n, (∑ r : Fin m, y r * M r i) * a i) = ∑ r : Fin m, y r * tau r := by
      rw [sum_swap_mul]
      refine Finset.sum_congr rfl fun r _ => by rw [hMa r]
    have hFbound : lam * (∑ i : Fin n, F i * a i) ≤ lam * E :=
      mul_le_mul_of_nonneg_left hFa hlam
    have hMubound : (∑ i : Fin n, mu i * a i) ≤ ∑ i : Fin n, mu i := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc mu i * a i ≤ mu i * 1 := mul_le_mul_of_nonneg_left (ha i).2 (hmu i)
        _ = mu i := mul_one _
    linarith
  · intro m n M F c1 c2 tau E P y1 y2 lam1 lam2 nu mu1 mu2 hlam1 hlam2 hmu1 hmu2 hnu
      hcol1 hcol2 a a' ha ha' hMa hMa' hFa hFa' hP
    have h1 : (∑ i : Fin n, c1 i * a i) ≤
        ∑ i : Fin n, ((∑ r : Fin m, y1 r * M r i) + lam1 * F i + nu i + mu1 i) * a i := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcol1 i) (ha i).1
    have h2 : (∑ i : Fin n, c2 i * a' i) ≤
        ∑ i : Fin n, ((∑ r : Fin m, y2 r * M r i) + lam2 * F i - nu i + mu2 i) * a' i := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcol2 i) (ha' i).1
    have hsp1 : (∑ i : Fin n, ((∑ r : Fin m, y1 r * M r i) + lam1 * F i + nu i + mu1 i) * a i) =
        (∑ r : Fin m, y1 r * tau r) + lam1 * (∑ i : Fin n, F i * a i) +
        (∑ i : Fin n, nu i * a i) + (∑ i : Fin n, mu1 i * a i) := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      rw [sum_swap_mul]
      congr 3
      refine Finset.sum_congr rfl fun r _ => by rw [hMa r]
    have hsp2 : (∑ i : Fin n, ((∑ r : Fin m, y2 r * M r i) + lam2 * F i - nu i + mu2 i) * a' i) =
        (∑ r : Fin m, y2 r * tau r) + lam2 * (∑ i : Fin n, F i * a' i) -
        (∑ i : Fin n, nu i * a' i) + (∑ i : Fin n, mu2 i * a' i) := by
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
      rw [sum_swap_mul]
      congr 3
      refine Finset.sum_congr rfl fun r _ => by rw [hMa' r]
    have hnu_cancel : (∑ i : Fin n, nu i * a i) = (∑ i : Fin n, nu i * a' i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hPi : P i
      · rw [hP i hPi]
      · rw [hnu i hPi, zero_mul, zero_mul]
    have hF1 : lam1 * (∑ i : Fin n, F i * a i) ≤ lam1 * E := mul_le_mul_of_nonneg_left hFa hlam1
    have hF2 : lam2 * (∑ i : Fin n, F i * a' i) ≤ lam2 * E := mul_le_mul_of_nonneg_left hFa' hlam2
    have hm1 : (∑ i : Fin n, mu1 i * a i) ≤ ∑ i : Fin n, mu1 i := by
      refine Finset.sum_le_sum fun i _ => by
        calc mu1 i * a i ≤ mu1 i * 1 := mul_le_mul_of_nonneg_left (ha i).2 (hmu1 i)
          _ = mu1 i := mul_one _
    have hm2 : (∑ i : Fin n, mu2 i * a' i) ≤ ∑ i : Fin n, mu2 i := by
      refine Finset.sum_le_sum fun i _ => by
        calc mu2 i * a' i ≤ mu2 i * 1 := mul_le_mul_of_nonneg_left (ha' i).2 (hmu2 i)
          _ = mu2 i := mul_one _
    have htau_add : (∑ r : Fin m, (y1 r + y2 r) * tau r) =
        (∑ r : Fin m, y1 r * tau r) + (∑ r : Fin m, y2 r * tau r) := by
      simp only [add_mul, Finset.sum_add_distrib]
    have hmu_add : (∑ i : Fin n, (mu1 i + mu2 i)) = (∑ i : Fin n, mu1 i) + (∑ i : Fin n, mu2 i) := by
      rw [Finset.sum_add_distrib]
    linarith

/-- Theorem 2 (General Hitting-Set Minimax EMG Lower-Bound Soundness):
If a finite witness-pair pool `W` cannot be separated by any `k`-element subset `S ⊆ E`,
then no `k`-muscle EMG placement in `E` can reduce worst-case ambiguity below `theta`. -/
theorem hitting_set_minimax_emg_lower_bound_soundness :
    ∀ {n : Nat} (A : (Fin n → ℚ) → Prop) (w : Fin n → ℚ) (E : Finset (Fin n))
      (k : Nat) (theta : ℚ) (W : List (Fin n × (Fin n → ℚ) × (Fin n → ℚ))),
      (∀ p ∈ W, A p.2.1 ∧ A p.2.2 ∧ w p.1 * (p.2.1 p.1 - p.2.2 p.1) ≥ theta) →
      (∀ S : Finset (Fin n), S ⊆ E → S.card ≤ k →
        ∃ p ∈ W, ∀ i ∈ S, p.2.1 i = p.2.2 i) →
      ∀ S : Finset (Fin n), S ⊆ E → S.card ≤ k →
        ∃ j : Fin n, ∃ a1 a2 : Fin n → ℚ,
          A a1 ∧ A a2 ∧ (∀ i ∈ S, a1 i = a2 i) ∧ w j * (a1 j - a2 j) ≥ theta := by
  intro n A w E k theta W hW hHit S hSE hcard
  obtain ⟨⟨j, a1, a2⟩, hmem, hagree⟩ := hHit S hSE hcard
  obtain ⟨ha1, ha2, hgap⟩ := hW (j, a1, a2) hmem
  exact ⟨j, a1, a2, ha1, ha2, hagree, hgap⟩

/-- Theorem 3 (General Post-Weakening Anti-Gravity & L1 Pareto-Wall Soundness):
Part (a): Linearized variable substitution `v_i = (1 - w_i) u_i` yields exact post-weakening
voluntary anti-gravity equilibrium whenever `0 ≤ w_i < 1`.
Part (b): Exact LP-duality lower bound on the `L1` dystonic torque residual under a cumulative
anterior dysphagia-exposure ceiling `G` and per-muscle weakening cap `wMax`. -/
theorem post_weakening_antigravity_and_safety_soundness :
    (∀ {m n : Nat} (M : Fin m → Fin n → ℚ) (tau : Fin m → ℚ) (uCap : ℚ) (w : Fin n → ℚ),
      (∀ i, 0 ≤ w i ∧ w i < 1) →
      0 ≤ uCap →
      ((∃ v : Fin n → ℚ, (∀ i, 0 ≤ v i ∧ v i ≤ uCap * (1 - w i)) ∧ (∀ r, ∑ i, M r i * v i = tau r)) ↔
       (∃ u : Fin n → ℚ, (∀ i, 0 ≤ u i ∧ u i ≤ uCap) ∧ (∀ r, ∑ i, M r i * (1 - w i) * u i = tau r)))) ∧
    (∀ {m n : Nat} (R : Fin m → Fin n → ℚ) (tau : Fin m → ℚ) (dys : Fin n → ℚ)
       (G wMax : ℚ) (u : Fin m → ℚ) (gamma : ℚ) (beta : Fin n → ℚ),
      0 ≤ wMax →
      (∀ r, -1 ≤ u r ∧ u r ≤ 1) →
      0 ≤ gamma →
      (∀ i, 0 ≤ beta i) →
      (∀ i, (∑ r, u r * R r i) ≤ gamma * dys i + beta i) →
      ∀ w : Fin n → ℚ,
        (∀ i, 0 ≤ w i ∧ w i ≤ wMax) →
        (∑ i, dys i * w i) ≤ G →
        (∑ r, |tau r - ∑ i, R r i * w i|) ≥
          (∑ r, u r * tau r) - gamma * G - wMax * (∑ i, beta i)) := by
  constructor
  · intro m n M tau uCap w hw _huCap
    constructor
    · rintro ⟨v, hv, hMv⟩
      refine ⟨fun i => v i / (1 - w i), ?_, ?_⟩
      · intro i
        have hpos : 0 < 1 - w i := by linarith [(hw i).2]
        constructor
        · exact div_nonneg (hv i).1 (le_of_lt hpos)
        · exact (div_le_iff₀ hpos).2 (hv i).2
      · intro r
        rw [← hMv r]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (1 - w i : ℚ) ≠ 0 := by linarith [(hw i).2]
        field_simp [hne]
    · rintro ⟨u, hu, hMu⟩
      refine ⟨fun i => (1 - w i) * u i, ?_, ?_⟩
      · intro i
        have hpos : 0 < 1 - w i := by linarith [(hw i).2]
        constructor
        · exact mul_nonneg (le_of_lt hpos) (hu i).1
        · calc (1 - w i) * u i ≤ (1 - w i) * uCap := mul_le_mul_of_nonneg_left (hu i).2 (le_of_lt hpos)
            _ = uCap * (1 - w i) := mul_comm _ _
      · intro r
        rw [← hMu r]
        refine Finset.sum_congr rfl fun i _ => by ring
  · intro m n R tau dys G wMax u gamma beta hwMax hu hgam hbeta hcol w hw hdys
    have habs : (∑ r : Fin m, u r * (tau r - ∑ i : Fin n, R r i * w i)) ≤
        ∑ r : Fin m, |tau r - ∑ i : Fin n, R r i * w i| := by
      refine Finset.sum_le_sum fun r _ => ?_
      set d := tau r - ∑ i : Fin n, R r i * w i
      rcases le_total 0 d with hd | hd
      · rw [abs_of_nonneg hd]; nlinarith [(hu r).2]
      · rw [abs_of_nonpos hd]; nlinarith [(hu r).1]
    have hsplit : (∑ r : Fin m, u r * (tau r - ∑ i : Fin n, R r i * w i)) =
        (∑ r : Fin m, u r * tau r) - (∑ i : Fin n, (∑ r : Fin m, u r * R r i) * w i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [sum_swap_mul]
    have hupper : (∑ i : Fin n, (∑ r : Fin m, u r * R r i) * w i) ≤
        gamma * G + wMax * (∑ i : Fin n, beta i) := by
      have h1 : (∑ i : Fin n, (∑ r : Fin m, u r * R r i) * w i) ≤
          ∑ i : Fin n, (gamma * dys i + beta i) * w i := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcol i) (hw i).1
      have h2 : (∑ i : Fin n, (gamma * dys i + beta i) * w i) =
          gamma * (∑ i : Fin n, dys i * w i) + (∑ i : Fin n, beta i * w i) := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      have h3 : gamma * (∑ i : Fin n, dys i * w i) ≤ gamma * G :=
        mul_le_mul_of_nonneg_left hdys hgam
      have h4 : (∑ i : Fin n, beta i * w i) ≤ wMax * (∑ i : Fin n, beta i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc beta i * w i ≤ beta i * wMax := mul_le_mul_of_nonneg_left (hw i).2 (hbeta i)
          _ = wMax * beta i := mul_comm _ _
      linarith
    linarith

end DytBoNT
