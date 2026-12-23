/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DytBoNT.Defs
import DytBoNT.Farkas
import DytBoNT.Theorems

/-!
# Solution

The ten exported theorems of `Challenge.lean`, proved in `DytBoNT.Farkas` and `DytBoNT.Theorems`.
This file does not import `Challenge.lean`.
-/

@[expose] public section

namespace DytBoNT

theorem lp_farkas_identifiability_soundness_thm :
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
          (∑ r, (y1 r + y2 r) * tau r) + (lam1 + lam2) * E + ∑ i, (mu1 i + mu2 i)) :=
  lp_farkas_identifiability_soundness

theorem hitting_set_minimax_emg_lower_bound_soundness_thm :
    ∀ {n : Nat} (A : (Fin n → ℚ) → Prop) (w : Fin n → ℚ) (E : Finset (Fin n))
      (k : Nat) (theta : ℚ) (W : List (Fin n × (Fin n → ℚ) × (Fin n → ℚ))),
      (∀ p ∈ W, A p.2.1 ∧ A p.2.2 ∧ w p.1 * (p.2.1 p.1 - p.2.2 p.1) ≥ theta) →
      (∀ S : Finset (Fin n), S ⊆ E → S.card ≤ k →
        ∃ p ∈ W, ∀ i ∈ S, p.2.1 i = p.2.2 i) →
      ∀ S : Finset (Fin n), S ⊆ E → S.card ≤ k →
        ∃ j : Fin n, ∃ a1 a2 : Fin n → ℚ,
          A a1 ∧ A a2 ∧ (∀ i ∈ S, a1 i = a2 i) ∧ w j * (a1 j - a2 j) ≥ theta :=
  hitting_set_minimax_emg_lower_bound_soundness

theorem post_weakening_antigravity_and_safety_soundness_thm :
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
          (∑ r, u r * tau r) - gamma * G - wMax * (∑ i, beta i)) :=
  post_weakening_antigravity_and_safety_soundness

theorem hyoid_model_exact_anatomical_invariants_thm :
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
    extCapFlexP2.sum = 42982 :=
  hyoid_model_exact_anatomical_invariants

theorem torticollis_and_anterocollis_farkas_identifiability_thm :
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
      aHi ⟨11, by decide⟩ - aLo ⟨11, by decide⟩ ≥ (66 : ℚ) / 100) :=
  torticollis_and_anterocollis_farkas_identifiability

theorem superficial_emg_identifiability_barrier_thm :
    ∃ a1 a2 : Fin 28 → ℚ,
      FeasibleAct mixedM mixedTau forceCap10 mixedECap a1 ∧
      FeasibleAct mixedM mixedTau forceCap10 mixedECap a2 ∧
      AgreeOn sup8Idx a1 a2 ∧
      (mixedWNorm.getD 18 0 : ℚ) * (a1 ⟨18, by decide⟩ - a2 ⟨18, by decide⟩) ≥ 2400 :=
  superficial_emg_identifiability_barrier

theorem laterocollis_k2_exact_minimax_emg_optimality_thm :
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
      (laterocollisWNorm.getD 10 0 : ℚ) * (a1 ⟨10, by decide⟩ - a2 ⟨10, by decide⟩) ≥ 2330) :=
  laterocollis_k2_exact_minimax_emg_optimality

theorem torticollis_k3_beats_all8_superficial_emg_thm :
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
  torticollis_k3_beats_all8_superficial_emg

theorem certified_safe_bont_allocations_four_phenotypes_thm :
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual retrocollisR retrocollisTauExtra w ≤ 5700) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual anterocollisR anterocollisTauExtra w ≤ 5425) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual torticollisR torticollisTauExtra w ≤ 2020) ∧
    (∃ w : Fin 28 → ℚ, CertifiedSafeBoNT w ∧ L1Residual mixedR mixedTauExtra w ≤ 4450) :=
  certified_safe_bont_allocations_four_phenotypes

theorem unsafe_bont_failure_witnesses_and_pareto_wall_thm :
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
      L1Residual anterocollisR anterocollisTauExtra w ≥ 5422) :=
  unsafe_bont_failure_witnesses_and_pareto_wall

end DytBoNT
