/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DytBoNT.Defs
import DytBoNT.Certs
import DytBoNT.Farkas
import DytBoNT.Verify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# DytBoNT.Theorems

Proofs of concrete Theorems 4–10 on the exact rationalized Mortensen-Vasavada-Merryweather
(2018) HYOID 72-actuator OpenSim cervical musculoskeletal model (`Mortensen2018.osim`).
-/

@[expose] public section

namespace DytBoNT

open DytBoNT.Certs
open DytBoNT.Verify

/-! ### Theorem 4: Exact anatomical invariants & full rank 6 of `M0` -/

private def checkM0RightInv : Bool :=
  (0 < M0Inv6Den) &&
  allFinBool 6 (fun r => allFinBool 6 (fun c =>
    let s := (List.range 6).foldl (fun acc k =>
      acc + (M0.getD r []).getD (rank6Cols.getD k 0) 0 * (M0Inv6Nums.getD k []).getD c 0) 0
    decide (s = if r == c then (M0Inv6Den : Int) else 0)))

private theorem checkM0RightInv_ok : checkM0RightInv = true := by decide

private def m0RightInvFun (i : Fin 28) (c : Fin 6) : ℚ :=
  if i.1 = 11 then ((M0Inv6Nums.getD 0 []).getD c.1 0 : ℚ) / (M0Inv6Den : ℚ)
  else if i.1 = 10 then ((M0Inv6Nums.getD 1 []).getD c.1 0 : ℚ) / (M0Inv6Den : ℚ)
  else if i.1 = 21 then ((M0Inv6Nums.getD 2 []).getD c.1 0 : ℚ) / (M0Inv6Den : ℚ)
  else if i.1 = 20 then ((M0Inv6Nums.getD 3 []).getD c.1 0 : ℚ) / (M0Inv6Den : ℚ)
  else if i.1 = 9 then ((M0Inv6Nums.getD 4 []).getD c.1 0 : ℚ) / (M0Inv6Den : ℚ)
  else if i.1 = 3 then ((M0Inv6Nums.getD 5 []).getD c.1 0 : ℚ) / (M0Inv6Den : ℚ)
  else 0

private def checkM0RightInv28 : Bool :=
  (0 < M0Inv6Den) &&
  allFinBool 6 (fun r => allFinBool 6 (fun c =>
    let s :=
      (M0.getD r []).getD 11 0 * (M0Inv6Nums.getD 0 []).getD c 0 +
      (M0.getD r []).getD 10 0 * (M0Inv6Nums.getD 1 []).getD c 0 +
      (M0.getD r []).getD 21 0 * (M0Inv6Nums.getD 2 []).getD c 0 +
      (M0.getD r []).getD 20 0 * (M0Inv6Nums.getD 3 []).getD c 0 +
      (M0.getD r []).getD 9 0 * (M0Inv6Nums.getD 4 []).getD c 0 +
      (M0.getD r []).getD 3 0 * (M0Inv6Nums.getD 5 []).getD c 0
    decide (s = if r == c then (M0Inv6Den : Int) else 0)))

private theorem checkM0RightInv28_ok : checkM0RightInv28 = true := by decide

theorem hyoid_model_exact_anatomical_invariants :
    forceCap10.sum = 47626 ∧
    forceCap10.sum + hyoidForceCap10 = 62330 ∧
    (∀ i : Fin 28, 0 < forceCap10.getD i.1 0) ∧
    (∃ B : Fin 28 → Fin 6 → ℚ, ∀ r c : Fin 6,
      (∑ i : Fin 28, ((M0.getD r.1 []).getD i.1 0 : ℚ) * B i c) = if r = c then 1 else 0) ∧
    ((M0.getD 2 []).getD 9 0 < 0 ∧
      (M0.getD 3 []).getD 9 0 = 0 ∧ (M0.getD 4 []).getD 9 0 = 0 ∧ (M0.getD 5 []).getD 9 0 = 0) ∧
    ((M0.getD 0 []).getD 3 0 = 0 ∧ (M0.getD 1 []).getD 3 0 = 0 ∧ (M0.getD 2 []).getD 3 0 = 0 ∧
      (M0.getD 3 []).getD 3 0 > 0 ∧ (M0.getD 4 []).getD 3 0 > 0) ∧
    extCapFlexP1.sum = 53898 ∧
    extCapFlexP2.sum = 42982 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · have hpos : allFinBool 28 (fun i => decide (0 < forceCap10.getD i 0)) = true := by decide
    intro i; simpa using allFinBool_sound hpos i
  · refine ⟨m0RightInvFun, fun r c => ?_⟩
    have hok := checkM0RightInv28_ok
    simp only [checkM0RightInv28, Bool.and_eq_true] at hok
    have hDpos : (0 : ℚ) < (M0Inv6Den : ℚ) := Nat.cast_pos.mpr (of_decide_eq_true hok.1)
    have hrc := allFinBool_sound (allFinBool_sound hok.2 r) c
    simp only [decide_eq_true_eq] at hrc
    have hsum28 : (∑ i : Fin 28, ((M0.getD r.1 []).getD i.1 0 : ℚ) * m0RightInvFun i c) =
        (((M0.getD r.1 []).getD 11 0 : ℚ) * ((M0Inv6Nums.getD 0 []).getD c.1 0 : ℚ) +
         ((M0.getD r.1 []).getD 10 0 : ℚ) * ((M0Inv6Nums.getD 1 []).getD c.1 0 : ℚ) +
         ((M0.getD r.1 []).getD 21 0 : ℚ) * ((M0Inv6Nums.getD 2 []).getD c.1 0 : ℚ) +
         ((M0.getD r.1 []).getD 20 0 : ℚ) * ((M0Inv6Nums.getD 3 []).getD c.1 0 : ℚ) +
         ((M0.getD r.1 []).getD 9 0 : ℚ) * ((M0Inv6Nums.getD 4 []).getD c.1 0 : ℚ) +
         ((M0.getD r.1 []).getD 3 0 : ℚ) * ((M0Inv6Nums.getD 5 []).getD c.1 0 : ℚ)) /
        (M0Inv6Den : ℚ) := by
      rw [Fin.sum_univ_def]
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, m0RightInvFun, Fin.val_zero, Fin.val_succ,
        Nat.reduceEqDiff, ↓reduceIte, mul_zero, add_zero, zero_add]
      ring
    rw [hsum28, div_eq_iff (ne_of_gt hDpos)]
    by_cases heq : r = c
    · subst heq
      have htr : (r.1 == r.1) = true := by simp
      rw [htr] at hrc; simp only [↓reduceIte] at hrc
      simp only [↓reduceIte, one_mul]
      exact_mod_cast hrc
    · have hfl : (r.1 == c.1) = false := beq_false_of_ne (fun h => heq (Fin.ext h))
      rw [hfl] at hrc; simp only [Bool.false_eq_true, ↓reduceIte] at hrc
      simp only [heq, ↓reduceIte, zero_mul]
      exact_mod_cast hrc

/-! ### Theorem 5: Exact Farkas identifiability certificates (R_Torticollis & Anterocollis) -/

private theorem t5_torti_oci_ok :
    checkSingleDualInt torticollisM torticollisTau forceCap10 torticollisECap t5_torti_ObliquusCapInf_R_min 79 100 = true := by decide
private theorem t5_torti_lcap_ok :
    checkSingleDualInt torticollisM torticollisTau forceCap10 torticollisECap t5_torti_LongusCapitis_R_min 92 100 = true := by decide
private theorem t5_torti_utrap_lo_ok :
    checkSingleDualInt torticollisM torticollisTau forceCap10 torticollisECap t5_torti_UpperTrapezius_L_min 28 100 = true := by decide
private theorem t5_torti_utrap_hi_ok :
    checkSingleDualInt torticollisM torticollisTau forceCap10 torticollisECap t5_torti_UpperTrapezius_L_max 40 100 = true := by decide

private theorem t5_antero_lcapL_ok :
    checkSingleDualInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_LongusCapitis_L_min 54 100 = true := by decide
private theorem t5_antero_lcapR_ok :
    checkSingleDualInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_LongusCapitis_R_min 54 100 = true := by decide
private theorem t5_antero_scmL_lo_ok :
    checkSingleDualInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_SCM_L_min 12 100 = true := by decide
private theorem t5_antero_scmL_hi_ok :
    checkSingleDualInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_SCM_L_max 20 100 = true := by decide
private theorem t5_antero_scmR_lo_ok :
    checkSingleDualInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_SCM_R_min 12 100 = true := by decide
private theorem t5_antero_scmR_hi_ok :
    checkSingleDualInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_SCM_R_max 20 100 = true := by decide

private theorem t5_uncon_lo_ok :
    checkFeasibleInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_uncon_lo false = true := by decide
private theorem t5_uncon_hi_ok :
    checkFeasibleInt anterocollisM anterocollisTau forceCap10 anterocollisECap t5_antero_uncon_hi false = true := by decide
private theorem t5_uncon_diff_ok :
    decide (0 < t5_antero_uncon_lo.denom ∧ 0 < t5_antero_uncon_hi.denom ∧
      100 * (t5_antero_uncon_hi.nums.getD 11 0 * (t5_antero_uncon_lo.denom : Int) -
             t5_antero_uncon_lo.nums.getD 11 0 * (t5_antero_uncon_hi.denom : Int)) ≥
      66 * (t5_antero_uncon_hi.denom : Int) * (t5_antero_uncon_lo.denom : Int)) = true := by decide

theorem torticollis_and_anterocollis_farkas_identifiability :
    (∀ a : Fin 28 → ℚ, FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a →
      a ⟨9, by decide⟩ ≥ (79 : ℚ) / 100 ∧
      a ⟨5, by decide⟩ ≥ (92 : ℚ) / 100 ∧
      (28 : ℚ) / 100 ≤ a ⟨26, by decide⟩ ∧ a ⟨26, by decide⟩ ≤ (40 : ℚ) / 100) ∧
    (∀ a : Fin 28 → ℚ, FeasibleAct anterocollisM anterocollisTau forceCap10 anterocollisECap a →
      a ⟨4, by decide⟩ ≥ (54 : ℚ) / 100 ∧
      a ⟨5, by decide⟩ ≥ (54 : ℚ) / 100 ∧
      (12 : ℚ) / 100 ≤ a ⟨10, by decide⟩ ∧ a ⟨10, by decide⟩ ≤ (20 : ℚ) / 100 ∧
      (12 : ℚ) / 100 ≤ a ⟨11, by decide⟩ ∧ a ⟨11, by decide⟩ ≤ (20 : ℚ) / 100) ∧
    (∃ aLo aHi : Fin 28 → ℚ,
      FeasibleUncon anterocollisM anterocollisTau aLo ∧
      FeasibleUncon anterocollisM anterocollisTau aHi ∧
      aHi ⟨11, by decide⟩ - aLo ⟨11, by decide⟩ ≥ (66 : ℚ) / 100) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · exact ⟨
      by simpa using checkSingleDualInt_min_sound (j := ⟨9, by decide⟩) rfl rfl t5_torti_oci_ok ha,
      by simpa using checkSingleDualInt_min_sound (j := ⟨5, by decide⟩) rfl rfl t5_torti_lcap_ok ha,
      by simpa using checkSingleDualInt_min_sound (j := ⟨26, by decide⟩) rfl rfl t5_torti_utrap_lo_ok ha,
      by simpa using checkSingleDualInt_max_sound (j := ⟨26, by decide⟩) rfl rfl t5_torti_utrap_hi_ok ha⟩
  · exact ⟨
      by simpa using checkSingleDualInt_min_sound (j := ⟨4, by decide⟩) rfl rfl t5_antero_lcapL_ok ha,
      by simpa using checkSingleDualInt_min_sound (j := ⟨5, by decide⟩) rfl rfl t5_antero_lcapR_ok ha,
      by simpa using checkSingleDualInt_min_sound (j := ⟨10, by decide⟩) rfl rfl t5_antero_scmL_lo_ok ha,
      by simpa using checkSingleDualInt_max_sound (j := ⟨10, by decide⟩) rfl rfl t5_antero_scmL_hi_ok ha,
      by simpa using checkSingleDualInt_min_sound (j := ⟨11, by decide⟩) rfl rfl t5_antero_scmR_lo_ok ha,
      by simpa using checkSingleDualInt_max_sound (j := ⟨11, by decide⟩) rfl rfl t5_antero_scmR_hi_ok ha⟩
  · refine ⟨toFun t5_antero_uncon_lo, toFun t5_antero_uncon_hi,
      checkFeasibleInt_uncon_sound t5_uncon_lo_ok,
      checkFeasibleInt_uncon_sound t5_uncon_hi_ok, ?_⟩
    have hdiff := of_decide_eq_true t5_uncon_diff_ok
    obtain ⟨hd1, hd2, hineq⟩ := hdiff
    have hD1 : (0 : ℚ) < (t5_antero_uncon_lo.denom : ℚ) := Nat.cast_pos.mpr hd1
    have hD2 : (0 : ℚ) < (t5_antero_uncon_hi.denom : ℚ) := Nat.cast_pos.mpr hd2
    unfold toFun
    have hrew : (t5_antero_uncon_hi.nums.getD 11 0 : ℚ) / (t5_antero_uncon_hi.denom : ℚ) -
        (t5_antero_uncon_lo.nums.getD 11 0 : ℚ) / (t5_antero_uncon_lo.denom : ℚ) =
        ((t5_antero_uncon_hi.nums.getD 11 0 : ℚ) * (t5_antero_uncon_lo.denom : ℚ) -
         (t5_antero_uncon_lo.nums.getD 11 0 : ℚ) * (t5_antero_uncon_hi.denom : ℚ)) /
        ((t5_antero_uncon_hi.denom : ℚ) * (t5_antero_uncon_lo.denom : ℚ)) := by
      field_simp [ne_of_gt hD1, ne_of_gt hD2]
    rw [ge_iff_le, hrew, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 100) (mul_pos hD2 hD1)]
    have hq : 66 * (t5_antero_uncon_hi.denom : ℚ) * (t5_antero_uncon_lo.denom : ℚ) ≤
        100 * ((t5_antero_uncon_hi.nums.getD 11 0 : ℚ) * (t5_antero_uncon_lo.denom : ℚ) -
          (t5_antero_uncon_lo.nums.getD 11 0 : ℚ) * (t5_antero_uncon_hi.denom : ℚ)) := by
      exact_mod_cast hineq
    linarith

/-! ### Theorem 6: Superficial 8-EMG identifiability barrier on `Mixed_Torti_Latero` -/

private theorem t6_a1_ok :
    checkFeasibleInt mixedM mixedTau forceCap10 mixedECap t6_mixed_a1 true = true := by decide
private theorem t6_a2_ok :
    checkFeasibleInt mixedM mixedTau forceCap10 mixedECap t6_mixed_a2 true = true := by decide
private theorem t6_agr_ok :
    checkAgreeInt sup8Idx t6_mixed_a1 t6_mixed_a2 = true := by decide
private theorem t6_gap_ok :
    checkGapGeInt mixedWNorm 18 t6_mixed_a1 t6_mixed_a2 2400 = true := by decide

theorem superficial_emg_identifiability_barrier :
    ∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct mixedM mixedTau forceCap10 mixedECap a1 ∧
      FeasibleAct mixedM mixedTau forceCap10 mixedECap a2 ∧
      AgreeOn sup8Idx a1 a2 ∧
      (mixedWNorm.getD 18 0 : ℚ) * (a1 ⟨18, by decide⟩ - a2 ⟨18, by decide⟩) ≥ 2400 :=
  ⟨toFun t6_mixed_a1, toFun t6_mixed_a2,
    checkFeasibleInt_act_sound t6_a1_ok,
    checkFeasibleInt_act_sound t6_a2_ok,
    checkAgreeInt_sound t6_agr_ok,
    by simpa using checkGapGeInt_sound (j := ⟨18, by decide⟩) t6_gap_ok⟩

/-! ### Theorem 7: `R_Laterocollis_Shoulder` `k = 2` exact global minimax EMG optimality -/

private theorem t7_ub_ok :
    checkAllPairDuals laterocollisM laterocollisTau forceCap10 laterocollisWNorm laterocollisECap
      latOpt2Idx 2080 t7_lat_opt2_duals = true := by decide
private theorem t7_core_ok :
    checkWitnessCoreK2 laterocollisM laterocollisTau forceCap10 laterocollisWNorm laterocollisECap
      2060 emgSafeIdx t7_global_lb_core = true := by decide
private theorem t7_grd_a1_ok :
    checkFeasibleInt laterocollisM laterocollisTau forceCap10 laterocollisECap t7_greedy_a1 true = true := by decide
private theorem t7_grd_a2_ok :
    checkFeasibleInt laterocollisM laterocollisTau forceCap10 laterocollisECap t7_greedy_a2 true = true := by decide
private theorem t7_grd_agr_ok :
    checkAgreeInt latGreedy2Idx t7_greedy_a1 t7_greedy_a2 = true := by decide
private theorem t7_grd_gap_ok :
    checkGapGeInt laterocollisWNorm 10 t7_greedy_a1 t7_greedy_a2 2480 = true := by decide
private theorem t7_c4_a1_ok :
    checkFeasibleInt laterocollisM laterocollisTau forceCap10 laterocollisECap t7_clin4_a1 true = true := by decide
private theorem t7_c4_a2_ok :
    checkFeasibleInt laterocollisM laterocollisTau forceCap10 laterocollisECap t7_clin4_a2 true = true := by decide
private theorem t7_c4_agr_ok :
    checkAgreeInt latClin4Idx t7_clin4_a1 t7_clin4_a2 = true := by decide
private theorem t7_c4_gap_ok :
    checkGapGeInt laterocollisWNorm 10 t7_clin4_a1 t7_clin4_a2 2330 = true := by decide

theorem laterocollis_k2_exact_minimax_emg_optimality :
    (∀ a1 a2 : Fin 28 → ℚ,
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 →
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 →
      AgreeOn latOpt2Idx a1 a2 →
      ∀ j : Fin 28, (laterocollisWNorm.getD j.1 0 : ℚ) * (a1 j - a2 j) ≤ 2080) ∧
    (∀ S : Finset (Fin 28), (∀ i ∈ S, i.1 ∈ emgSafeIdx) → S.card ≤ 2 →
      ∃ j : Fin 28, ∃ a1 a2 : Fin 28 → ℚ,
        FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 ∧
        FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 ∧
        (∀ i ∈ S, a1 i = a2 i) ∧
        (laterocollisWNorm.getD j.1 0 : ℚ) * (a1 j - a2 j) ≥ 2060) ∧
    (∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 ∧
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 ∧
      AgreeOn latGreedy2Idx a1 a2 ∧
      (laterocollisWNorm.getD 10 0 : ℚ) * (a1 ⟨10, by decide⟩ - a2 ⟨10, by decide⟩) ≥ 2480) ∧
    (∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a1 ∧
      FeasibleAct laterocollisM laterocollisTau forceCap10 laterocollisECap a2 ∧
      AgreeOn latClin4Idx a1 a2 ∧
      (laterocollisWNorm.getD 10 0 : ℚ) * (a1 ⟨10, by decide⟩ - a2 ⟨10, by decide⟩) ≥ 2330) := by
  refine ⟨fun a1 a2 ha1 ha2 hS j => checkAllPairDuals_sound t7_ub_ok ha1 ha2 hS j,
    checkWitnessCoreK2_sound t7_core_ok, ?_, ?_⟩
  · exact ⟨toFun t7_greedy_a1, toFun t7_greedy_a2,
      checkFeasibleInt_act_sound t7_grd_a1_ok, checkFeasibleInt_act_sound t7_grd_a2_ok,
      checkAgreeInt_sound t7_grd_agr_ok,
      by simpa using checkGapGeInt_sound (j := ⟨10, by decide⟩) t7_grd_gap_ok⟩
  · exact ⟨toFun t7_clin4_a1, toFun t7_clin4_a2,
      checkFeasibleInt_act_sound t7_c4_a1_ok, checkFeasibleInt_act_sound t7_c4_a2_ok,
      checkAgreeInt_sound t7_c4_agr_ok,
      by simpa using checkGapGeInt_sound (j := ⟨10, by decide⟩) t7_c4_gap_ok⟩

/-! ### Theorem 8: `R_Torticollis` `k = 3` optimal EMG beats all-8 superficial EMG -/

private theorem t8_ub_ok :
    checkAllPairDuals torticollisM torticollisTau forceCap10 torticollisWNorm torticollisECap
      tortiOpt3Idx 750 t8_torti_opt3_duals = true := by decide
private theorem t8_s8_a1_ok :
    checkFeasibleInt torticollisM torticollisTau forceCap10 torticollisECap t8_sup8_a1 true = true := by decide
private theorem t8_s8_a2_ok :
    checkFeasibleInt torticollisM torticollisTau forceCap10 torticollisECap t8_sup8_a2 true = true := by decide
private theorem t8_s8_agr_ok :
    checkAgreeInt sup8Idx t8_sup8_a1 t8_sup8_a2 = true := by decide
private theorem t8_s8_gap_ok :
    checkGapGeInt torticollisWNorm 14 t8_sup8_a1 t8_sup8_a2 1420 = true := by decide

theorem torticollis_k3_beats_all8_superficial_emg :
    (∀ a1 a2 : Fin 28 → ℚ,
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a1 →
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a2 →
      AgreeOn tortiOpt3Idx a1 a2 →
      ∀ j : Fin 28, (torticollisWNorm.getD j.1 0 : ℚ) * (a1 j - a2 j) ≤ 750) ∧
    (∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a1 ∧
      FeasibleAct torticollisM torticollisTau forceCap10 torticollisECap a2 ∧
      AgreeOn sup8Idx a1 a2 ∧
      (torticollisWNorm.getD 14 0 : ℚ) * (a1 ⟨14, by decide⟩ - a2 ⟨14, by decide⟩) ≥ 1420) :=
  ⟨fun a1 a2 ha1 ha2 hS j => checkAllPairDuals_sound t8_ub_ok ha1 ha2 hS j,
   ⟨toFun t8_sup8_a1, toFun t8_sup8_a2,
     checkFeasibleInt_act_sound t8_s8_a1_ok, checkFeasibleInt_act_sound t8_s8_a2_ok,
     checkAgreeInt_sound t8_s8_agr_ok,
     by simpa using checkGapGeInt_sound (j := ⟨14, by decide⟩) t8_s8_gap_ok⟩⟩

/-! ### Theorem 9: Certified safe sparse BoNT allocations across 4 canonical phenotypes -/

private theorem t9_retro_safe_ok :
    checkSafeBoNTInt t9_w_retro t9_v_retro_p0 t9_v_retro_p1 t9_v_retro_p2 t9_v_retro_p3 t9_v_retro_p4 = true := by decide
private theorem t9_antero_safe_ok :
    checkSafeBoNTInt t9_w_antero t9_v_antero_p0 t9_v_antero_p1 t9_v_antero_p2 t9_v_antero_p3 t9_v_antero_p4 = true := by decide
private theorem t9_torti_safe_ok :
    checkSafeBoNTInt t9_w_torti t9_v_torti_p0 t9_v_torti_p1 t9_v_torti_p2 t9_v_torti_p3 t9_v_torti_p4 = true := by decide
private theorem t9_mixed_safe_ok :
    checkSafeBoNTInt t9_w_mixed t9_v_mixed_p0 t9_v_mixed_p1 t9_v_mixed_p2 t9_v_mixed_p3 t9_v_mixed_p4 = true := by decide

private theorem t9_retro_res_ok : decide (l1Res1000 retrocollisR retrocollisTauExtra t9_w_retro ≤ 5700 * 1000) = true := by decide
private theorem t9_antero_res_ok : decide (l1Res1000 anterocollisR anterocollisTauExtra t9_w_antero ≤ 5425 * 1000) = true := by decide
private theorem t9_torti_res_ok : decide (l1Res1000 torticollisR torticollisTauExtra t9_w_torti ≤ 2020 * 1000) = true := by decide
private theorem t9_mixed_res_ok : decide (l1Res1000 mixedR mixedTauExtra t9_w_mixed ≤ 4450 * 1000) = true := by decide

private lemma l1Res_le_of_int {R : List (List Int)} {tauExtra wNums : List Int} {ub : Int}
    (h : decide (l1Res1000 R tauExtra wNums ≤ ub * 1000) = true) :
    L1Residual R tauExtra (toW1000 wNums) ≤ (ub : ℚ) := by
  rw [l1Res1000_eq, div_le_iff₀ (by norm_num : (0 : ℚ) < 1000)]
  exact_mod_cast of_decide_eq_true h

theorem certified_safe_bont_allocations_four_phenotypes :
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual retrocollisR retrocollisTauExtra w ≤ 5700) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual anterocollisR anterocollisTauExtra w ≤ 5425) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual torticollisR torticollisTauExtra w ≤ 2020) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual mixedR mixedTauExtra w ≤ 4450) :=
  ⟨⟨toW1000 t9_w_retro, checkSafeBoNTInt_sound t9_retro_safe_ok, l1Res_le_of_int t9_retro_res_ok⟩,
   ⟨toW1000 t9_w_antero, checkSafeBoNTInt_sound t9_antero_safe_ok, l1Res_le_of_int t9_antero_res_ok⟩,
   ⟨toW1000 t9_w_torti, checkSafeBoNTInt_sound t9_torti_safe_ok, l1Res_le_of_int t9_torti_res_ok⟩,
   ⟨toW1000 t9_w_mixed, checkSafeBoNTInt_sound t9_mixed_safe_ok, l1Res_le_of_int t9_mixed_res_ok⟩⟩

/-! ### Theorem 10: Unsafe BoNT failure witnesses & Anterocollis dysphagia-relief Pareto wall -/

private theorem t10_retro_w_ok :
    allFinBool 28 (fun i => decide (0 ≤ t10_w_unsafe_retro.getD i 0) && decide (t10_w_unsafe_retro.getD i 0 ≤ 700)) = true := by decide
private theorem t10_retro_dose_ok :
    decide (dotIntN 28 doseCost10 t10_w_unsafe_retro ≤ 1500 * 1000) = true := by decide
private theorem t10_retro_res_ok :
    decide (l1Res1000 retrocollisR retrocollisTauExtra t10_w_unsafe_retro ≤ 4340 * 1000) = true := by decide
private theorem t10_retro_ext_fail_ok :
    decide (100 * (extCapFlexP2.sum * 1000 - dotIntN 28 extCapFlexP2 t10_w_unsafe_retro) < 53 * extCapFlexP2.sum * 1000) = true := by decide

private theorem t10_antero_w_ok :
    allFinBool 28 (fun i => decide (0 ≤ t10_w_unsafe_antero.getD i 0) && decide (t10_w_unsafe_antero.getD i 0 ≤ 700)) = true := by decide
private theorem t10_antero_sp_ok :
    decide (countNonzero28 t10_w_unsafe_antero ≤ 4) = true := by decide
private theorem t10_antero_dose_ok :
    decide (dotIntN 28 doseCost10 t10_w_unsafe_antero ≤ 1500 * 1000) = true := by decide
private theorem t10_antero_res_ok :
    decide (l1Res1000 anterocollisR anterocollisTauExtra t10_w_unsafe_antero ≤ 3550 * 1000) = true := by decide
private theorem t10_antero_dys_fail_ok :
    decide (dotIntN 28 dysCost10 t10_w_unsafe_antero ≥ 1970 * 1000) = true := by decide

private theorem t10_wall_ok :
    checkWallDualInt anterocollisR anterocollisTauExtra dysCost10 400 5422
      t10_wall_denom t10_wall_u t10_wall_gamma t10_wall_beta = true := by decide

private lemma toW1000_bounds {wNums : List Int}
    (h : allFinBool 28 (fun i => decide (0 ≤ wNums.getD i 0) && decide (wNums.getD i 0 ≤ 700)) = true) :
    ∀ i : Fin 28, 0 ≤ toW1000 wNums i ∧ toW1000 wNums i ≤ (7 : ℚ) / 10 := by
  intro i
  have hi := allFinBool_sound h i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  unfold toW1000
  constructor
  · exact div_nonneg ((by exact_mod_cast hi.1)) (by norm_num)
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 1000) (by norm_num : (0 : ℚ) < 10)]
    have hq : (wNums.getD i.1 0 : ℚ) ≤ 700 := by exact_mod_cast hi.2
    linarith

theorem unsafe_bont_failure_witnesses_and_pareto_wall :
    (∃ w : Fin 28 → ℚ,
      (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) ∧
      dotQ doseCost10 w ≤ 1500 ∧
      L1Residual retrocollisR retrocollisTauExtra w ≤ 4340 ∧
      100 * (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ) * (1 - w i)) < 53 * (extCapFlexP2.sum : ℚ)) ∧
    (∃ w : Fin 28 → ℚ,
      (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) ∧
      SparsityAtMost 4 w ∧
      dotQ doseCost10 w ≤ 1500 ∧
      L1Residual anterocollisR anterocollisTauExtra w ≤ 3550 ∧
      dotQ dysCost10 w ≥ 1970) ∧
    (∀ w : Fin 28 → ℚ,
      (∀ i : Fin 28, 0 ≤ w i ∧ w i ≤ (7 : ℚ) / 10) →
      dotQ dysCost10 w ≤ 400 →
      L1Residual anterocollisR anterocollisTauExtra w ≥ 5422) := by
  refine ⟨?_, ?_, fun w hw hdys => checkWallDualInt_sound t10_wall_ok hw hdys⟩
  · refine ⟨toW1000 t10_w_unsafe_retro, toW1000_bounds t10_retro_w_ok, ?_, l1Res_le_of_int t10_retro_res_ok, ?_⟩
    · rw [dotQ_toW1000, div_le_iff₀ (by norm_num : (0 : ℚ) < 1000)]
      exact_mod_cast of_decide_eq_true t10_retro_dose_ok
    · have hsum : (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ) * (1 - toW1000 t10_w_unsafe_retro i)) =
          ((extCapFlexP2.sum : ℚ) * 1000 - (dotIntN 28 extCapFlexP2 t10_w_unsafe_retro : ℚ)) / 1000 := by
        have h1 : (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ) * (1 - toW1000 t10_w_unsafe_retro i)) =
            (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ)) - dotQ extCapFlexP2 (toW1000 t10_w_unsafe_retro) := by
          unfold dotQ; simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        have hs : (∑ i : Fin 28, (extCapFlexP2.getD i.1 0 : ℚ)) = (extCapFlexP2.sum : ℚ) := by
          have : (sumIntN 28 extCapFlexP2 : ℚ) = (extCapFlexP2.sum : ℚ) := by
            have hdec : sumIntN 28 extCapFlexP2 = extCapFlexP2.sum := by decide
            exact_mod_cast hdec
          rw [← this, sumIntN_cast_eq_sum]
        rw [h1, hs, dotQ_toW1000]; ring
      rw [hsum, ← mul_div_assoc, div_lt_iff₀ (by norm_num : (0 : ℚ) < 1000)]
      have hq : 100 * ((extCapFlexP2.sum : ℚ) * 1000 - (dotIntN 28 extCapFlexP2 t10_w_unsafe_retro : ℚ)) <
          53 * (extCapFlexP2.sum : ℚ) * 1000 := by
        exact_mod_cast of_decide_eq_true t10_retro_ext_fail_ok
      linarith
  · refine ⟨toW1000 t10_w_unsafe_antero, toW1000_bounds t10_antero_w_ok,
      sparsity_of_countNonzero28 (of_decide_eq_true t10_antero_sp_ok), ?_,
      l1Res_le_of_int t10_antero_res_ok, ?_⟩
    · rw [dotQ_toW1000, div_le_iff₀ (by norm_num : (0 : ℚ) < 1000)]
      exact_mod_cast of_decide_eq_true t10_antero_dose_ok
    · rw [dotQ_toW1000, ge_iff_le, le_div_iff₀ (by norm_num : (0 : ℚ) < 1000)]
      exact_mod_cast of_decide_eq_true t10_antero_dys_fail_ok

end DytBoNT
