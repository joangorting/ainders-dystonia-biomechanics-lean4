/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DytBoNT.Data
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card

/-!
# DytBoNT.Defs

Statement-level definitions over `ℚ` for cervical musculoskeletal inverse identifiability,
idealized exact-motor-pool sensor placement, and benchmark safety-constrained virtual-weakening
allocation derived from the open 72-actuator OpenSim HYOID cervical model (`Mortensen2018.osim`).
-/

@[expose] public section

namespace DytBoNT

/-- Exact rational inner product of an integer coefficient list against a `Fin 28 → ℚ` vector. -/
def dotQ (c : List Int) (x : Fin 28 → ℚ) : ℚ :=
  ∑ i : Fin 28, (c.getD i.1 0 : ℚ) * x i

/-- Unconstrained static-equilibrium feasibility (`0 ≤ a ≤ 1`, `M a = tau`). -/
def FeasibleUncon (M : List (List Int)) (tau : List Int) (a : Fin 28 → ℚ) : Prop :=
  (∀ i : Fin 28, 0 ≤ a i ∧ a i ≤ 1) ∧
  (∀ r : Fin 6, dotQ (M.getD r.1 []) a = (tau.getD r.1 0 : ℚ))

/-- Effort-bounded static-equilibrium feasibility (`0 ≤ a ≤ 1`, `M a = tau`, `F^T a ≤ eCap`). -/
def FeasibleAct (M : List (List Int)) (tau : List Int) (F : List Int) (eCap : Int)
    (a : Fin 28 → ℚ) : Prop :=
  FeasibleUncon M tau a ∧ dotQ F a ≤ (eCap : ℚ)

/-- Two activation vectors agree exactly on every motor-pool index listed in `S`
(idealized sensor observation model in which each sensor reports the exact activation of one motor pool). -/
def AgreeOn (S : List Nat) (a a' : Fin 28 → ℚ) : Prop :=
  ∀ i : Fin 28, i.1 ∈ S → a i = a' i

/-- Post-weakening voluntary anti-gravity equilibrium at posture `(M, tau)` with effort cap `uCap`:
there exists `u ∈ [0, uCap]^28` satisfying `∑_i M_{r,i} (1 - w_i) u_i = tau_r` for all 6 DOFs. -/
def PostWeakeningEquil (M : List (List Int)) (tau : List Int) (uCap : ℚ)
    (w : Fin 28 → ℚ) : Prop :=
  ∃ u : Fin 28 → ℚ,
    (∀ i : Fin 28, 0 ≤ u i ∧ u i ≤ uCap) ∧
    (∀ r : Fin 6,
      ∑ i : Fin 28, ((M.getD r.1 []).getD i.1 0 : ℚ) * (1 - w i) * u i = (tau.getD r.1 0 : ℚ))

/-- L1 norm of the residual dystonic torque `‖tauExtra - R w‖_1` across all 6 cervical DOFs. -/
def L1Residual (R : List (List Int)) (tauExtra : List Int) (w : Fin 28 → ℚ) : ℚ :=
  ∑ r : Fin 6, |(tauExtra.getD r.1 0 : ℚ) - dotQ (R.getD r.1 []) w|

/-- Sparsity predicate: at most `K` motor-pool entries of `w` are nonzero. -/
def SparsityAtMost (K : Nat) (w : Fin 28 → ℚ) : Prop :=
  (Finset.univ.filter (fun i : Fin 28 => w i ≠ 0)).card ≤ K

/-- Certified benchmark safety specification for a sparse cervical virtual-weakening vector `w`:
1. Per-motor-pool weakening bound `0 ≤ w_i ≤ 7/10` (≤ 70% isometric capacity attenuation),
2. Motor-pool support cap `‖w‖_0 ≤ 4` nonzero motor-pool entries,
3. Benchmark total-weakening proxy cap `dotQ doseCost10 w ≤ 1500` (`0.1`-scale benchmark proxy units; not clinical administered dose),
4. Benchmark anterior-exposure proxy cap `dotQ dysCost10 w ≤ 400` (`0.1`-scale benchmark proxy units; not clinical dysphagia exposure),
5. Anti-gravity extensor torque reserve `≥ 75%` of baseline in `Flex_20deg` (both Caput and Collis),
6. Exact post-weakening voluntary anti-gravity equilibrium across all 5 functional postures
   (`Neutral`, `Flex_20deg`, `Ext_15deg`, `RTilt_15deg`, `LTilt_15deg`). -/
def CertifiedSafeBoNT (w : Fin 28 → ℚ) : Prop :=
  (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) ∧
  SparsityAtMost 4 w ∧
  dotQ doseCost10 w ≤ 1500 ∧
  dotQ dysCost10 w ≤ 400 ∧
  4 * (∑ i : Fin 28, (extCapFlexP1.getD i.1 0 : ℚ) * (1 - w i)) ≥ 3 * (extCapFlexP1.sum : ℚ) ∧
  4 * (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ) * (1 - w i)) ≥ 3 * (extCapFlexP2.sum : ℚ) ∧
  PostWeakeningEquil safetyM0 safetyTau0 ((1 : ℚ) / 10) w ∧
  PostWeakeningEquil safetyM1 safetyTau1 ((3 : ℚ) / 20) w ∧
  PostWeakeningEquil safetyM2 safetyTau2 ((1 : ℚ) / 4) w ∧
  PostWeakeningEquil safetyM3 safetyTau3 ((3 : ℚ) / 20) w ∧
  PostWeakeningEquil safetyM4 safetyTau4 ((3 : ℚ) / 20) w

end DytBoNT
