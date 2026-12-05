module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.StrataConstruction

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Papers.arxiv_2608_19550.PlanarQuasiArcs

/-!
# Planar Hamming-Weight Strata Formula and Section 4.3 Remark

Formalizes the planar Hamming-weight-symmetric strata construction in $\mathrm{PG}(2, q)$ and
Section 4.3 Remark  of `arxivversion19Aug.tex`
(`arXiv:2608.19550v1`, lines 2016–2027), under standard Lean axioms.

## Main definitions
* `planarStrataMultiset`, `planarStrataExpectationFormula`.

## Main results
* `card_planarStrataMultiset`, `multisetRecoveryExpectation_planarStrataMultiset_congr`,
  `multisetRecoveryExpectation_planarStrataMultiset`,
  `worstCaseRecoveryExpectation_planarStrataMultiset`, `tendsto_planarStrata_19_18_0`,
  `exists_not_planarStrata_19_18_0_lt_08822`, `tendsto_planarStrata_5_6_0`,
  `exists_planarStrata_5_6_0_lt_08822`, `tendsto_planarStrata_optimal_approx`,
  `exists_planarStrata_optimal_approx_mem_Ioo`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Planar Hamming-Weight Strata Multiset and Closed-Form Formula -/

/-- Planar Hamming-weight-symmetric multiset $w_1 \Omega_1 + w_2 \Omega_2 + w_3 \Omega_3$. -/
noncomputable def planarStrataMultiset (F : Type*) [Field F] [Fintype F]
    (w₁ w₂ w₃ : ℕ) : Multiset (PG 2 F) :=
  hammingStrataMultiset 2 F ![w₁, w₂, w₃]

/-- Explicit unfolding of `planarStrataMultiset`. -/
theorem planarStrataMultiset_def (F : Type*) [Field F] [Fintype F] (w₁ w₂ w₃ : ℕ) :
    planarStrataMultiset F w₁ w₂ w₃ = hammingStrataMultiset 2 F ![w₁, w₂, w₃] := by rfl

private lemma planarStrataMultiset_eq_sum (F : Type*) [Field F] [Fintype F] (w₁ w₂ w₃ : ℕ) :
    planarStrataMultiset F w₁ w₂ w₃ = w₁ • (supportStratum 2 F 1).val +
      w₂ • (supportStratum 2 F 2).val + w₃ • (supportStratum 2 F 3).val := by
  rw [planarStrataMultiset_def, hammingStrataMultiset_def, Fin.sum_univ_three]; simp [add_assoc]

/-- Total cardinality of `planarStrataMultiset F w₁ w₂ w₃`. -/
@[simp, grind =]
theorem card_planarStrataMultiset (F : Type*) [Field F] [Fintype F] (w₁ w₂ w₃ : ℕ) :
    (planarStrataMultiset F w₁ w₂ w₃).card =
      3 * w₁ + 3 * (Fintype.card F - 1) * w₂ + (Fintype.card F - 1) ^ 2 * w₃ := by
  rw [planarStrataMultiset_def, card_hammingStrataMultiset, Fin.sum_univ_three]
  simp [Nat.choose]; ring

/-- Coordinate-permutation symmetry of `planarStrataMultiset` across fundamental points. -/
theorem multisetRecoveryExpectation_planarStrataMultiset_congr (F : Type*) [Field F] [Fintype F]
    (w₁ w₂ w₃ : ℕ) (i j : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i) (planarStrataMultiset F w₁ w₂ w₃) =
      multisetRecoveryExpectation (fundamentalPoint 2 F j) (planarStrataMultiset F w₁ w₂ w₃) :=
  planarStrataMultiset_def F w₁ w₂ w₃ ▸
    multisetRecoveryExpectation_hammingStrataMultiset_eq 2 F ![w₁, w₂, w₃] i j

/-- Closed-form recovery expectation formula for planar Hamming-weight strata. -/
noncomputable def planarStrataExpectationFormula (q w₁ w₂ w₃ : ℝ) : ℝ :=
  let n := 3 * w₁ + 3 * (q - 1) * w₂ + (q - 1) ^ 2 * w₃
  1 + (2 * w₁ + (q - 1) * w₂) / (n - (2 * w₁ + (q - 1) * w₂)) +
    2 * (q - 1) * (w₁ + w₂ + (q - 1) * w₃) / (n - (w₁ + w₂ + (q - 1) * w₃)) +
    (q - 1) ^ 2 * (3 * w₂ + (q - 2) * w₃) / (n - (3 * w₂ + (q - 2) * w₃)) -
    (q - 1) * (2 * w₁ / (n - w₁) + 3 * (q - 1) * w₂ / (n - w₂) + (q - 1) ^ 2 * w₃ / (n - w₃))

/-- Explicit unfolding of `planarStrataExpectationFormula`. -/
theorem planarStrataExpectationFormula_def (q w₁ w₂ w₃ : ℝ) :
    planarStrataExpectationFormula q w₁ w₂ w₃ =
      let n := 3 * w₁ + 3 * (q - 1) * w₂ + (q - 1) ^ 2 * w₃
      1 + (2 * w₁ + (q - 1) * w₂) / (n - (2 * w₁ + (q - 1) * w₂)) +
        2 * (q - 1) * (w₁ + w₂ + (q - 1) * w₃) / (n - (w₁ + w₂ + (q - 1) * w₃)) +
        (q - 1) ^ 2 * (3 * w₂ + (q - 2) * w₃) / (n - (3 * w₂ + (q - 2) * w₃)) -
        (q - 1) * (2 * w₁ / (n - w₁) + 3 * (q - 1) * w₂ / (n - w₂) +
          (q - 1) ^ 2 * w₃ / (n - w₃)) := by rfl

private lemma count_planarStrataMultiset {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 2 F)] (w₁ w₂ w₃ : ℕ) (Q : PG 2 F) :
    (planarStrataMultiset F w₁ w₂ w₃).count Q =
      if supportSize Q = 1 then w₁ else if supportSize Q = 2 then w₂ else w₃ := by
  simp only [planarStrataMultiset_eq_sum, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_eq_of_nodup (supportStratum 2 F _).nodup, Finset.mem_val,
    mem_supportStratum_iff]
  have h1 := one_le_supportSize Q; have h3 := supportSize_le Q
  rcases (by omega : supportSize Q = 1 ∨ supportSize Q = 2 ∨ supportSize Q = 3) with
    hs | hs | hs <;> simp [hs]

private lemma fundamentalPoint_mem_planarStrataMultiset {F : Type*} [Field F] [Fintype F]
    {w₁ : ℕ} (hw₁ : 1 ≤ w₁) (w₂ w₃ : ℕ) (i : Fin 3) :
    fundamentalPoint 2 F i ∈ planarStrataMultiset F w₁ w₂ w₃ := by
  classical
  rw [← Multiset.count_pos, count_planarStrataMultiset, supportSize_fundamentalPoint]
  simp only [ite_true]; omega

/-! ### 2. Telescoping Sum and $\mathrm{PG}(2, F)$ Point-Line Inclusion-Exclusion -/

private lemma cast_choose_two (m : ℕ) : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have hd : ((m + 1).descFactorial 2 : ℝ) = 2 * ((m + 1).choose 2 : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel] at hd
    push_cast at hd ⊢; linarith

private lemma sum_Icc_one_choose_div_choose {N m : ℕ} (hN : 2 ≤ N) (hm : m ≤ N) :
    (∑ s ∈ Finset.Icc 1 N, (m.choose s : ℝ) / (N.choose s : ℝ)) =
      (m : ℝ) / ((N : ℝ) + 1 - (m : ℝ)) := by
  have h0 : ∀ a b, a < b → ((a.choose b : ℝ) / (N.choose b : ℝ)) = 0 := fun a b h ↦ by
    rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div]
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · interval_cases m
    · rw [Finset.sum_eq_zero fun s hs ↦ h0 0 s (Finset.mem_Icc.mp hs).1]; simp
    · rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) from
        Finset.ext fun _ ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.choose_one_right, Nat.choose_one_right,
        Finset.sum_eq_zero fun s hs ↦ h0 1 s (by have := (Finset.mem_Icc.mp hs).1; omega)]; simp
  · rcases eq_or_lt_of_le hN with rfl | hN3
    · obtain rfl : m = 2 := by omega
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]; norm_num
    · rw [show Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) from
        Finset.ext fun _ ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        show (∑ s ∈ Finset.Icc 3 N, (m.choose s : ℝ) / (N.choose s : ℝ)) =
          binomialRatioSum (N + 1) m by rw [binomialRatioSum_def, Nat.add_sub_cancel],
        binomialRatioSum_eq (by omega : 4 ≤ N + 1) hm2 (by omega : m ≤ (N + 1) - 1),
        Nat.choose_one_right, Nat.choose_one_right, cast_choose_two m, cast_choose_two N]
      push_cast
      rw [show (N : ℝ) + 1 - 1 = (N : ℝ) by ring, show (N : ℝ) + 1 - 2 = (N : ℝ) - 1 by ring]
      field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), sub_ne_zero.mpr (by exact_mod_cast
        (by omega : N ≠ 1) : (N : ℝ) ≠ 1), sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast
          (by omega : m < N + 1) : (m : ℝ) < (N : ℝ) + 1))]; ring

private lemma finite_subspace {F : Type*} [Field F] [Finite F] :
    Finite (Projectivization.Subspace F (Fin 3 → F)) :=
  Finite.of_injective (fun W : Projectivization.Subspace F (Fin 3 → F) ↦
    (W.submodule : Set (Fin 3 → F)))
    (SetLike.coe_injective.comp Projectivization.Subspace.submodule.injective)

private lemma mem_iff_submodule_le {F : Type*} [Field F] (P : PG 2 F)
    (L : Projectivization.Subspace F (Fin 3 → F)) : P ∈ L ↔ P.submodule ≤ L.submodule := by
  rw [← Projectivization.Subspace.submodule_span_singleton P, OrderIso.le_iff_le,
    Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]; rfl

private lemma mem_span_singleton_iff_eq_pg {F : Type*} [Field F] (P Q : PG 2 F) :
    P ∈ Projectivization.Subspace.span ({Q} : Set (PG 2 F)) ↔ P = Q := by
  rw [mem_iff_submodule_le, Projectivization.Subspace.submodule_span_singleton]
  exact ⟨fun h ↦ Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq h
    (by simp [Projectivization.finrank_submodule])), fun h ↦ h ▸ le_rfl⟩

private lemma exists_projectivization_eq_submodule {F : Type*} [Field F]
    {H : Submodule F (Fin 3 → F)} (hH : Module.finrank F H = 1) :
    ∃ Q : PG 2 F, Q.submodule = H := by
  obtain ⟨v, hv0, hvs⟩ := finrank_eq_one_iff'.mp hH
  refine ⟨Projectivization.mk F (v : Fin 3 → F) (fun h ↦ hv0 (Subtype.ext h)), ?_⟩
  rw [Projectivization.submodule_mk]; ext x; rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ H.smul_mem c v.2,
    fun hx ↦ let ⟨c, hc⟩ := hvs ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩⟩

private lemma qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]; simp [add_comm]

private lemma line_sub_point_altCount_pg_two {F : Type*} [Field F] [Fintype F] (P : PG 2 F)
    (W : Projectivization.Subspace F (Fin 3 → F)) (hW_pos : 1 ≤ Module.finrank F W.submodule)
    (hPW : P ∉ W) (F₂ F₁ : Finset (Projectivization.Subspace F (Fin 3 → F)))
    (hF₂ : ∀ L, L ∈ F₂ ↔ Module.finrank F L.submodule = 2 ∧ P ∉ L ∧ W ≤ L)
    (hF₁ : ∀ L, L ∈ F₁ ↔ Module.finrank F L.submodule = 1 ∧ P ∉ L ∧ W ≤ L) :
    (1 : ℝ) = (F₂.card : ℝ) - ((Fintype.card F : ℝ) - 1) * (F₁.card : ℝ) := by
  classical
  have hPnle : ¬ P.submodule ≤ W.submodule := (mem_iff_submodule_le P W).not.mp hPW
  have hW2 : Module.finrank F W.submodule ≤ 2 := by_contra fun hgt ↦ hPnle
    ((Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W.submodule)
      (by rw [Module.finrank_fin_fun]; omega))) ▸ le_top)
  have huniq : ∀ k (Fk : Finset (Projectivization.Subspace F (Fin 3 → F))),
      (∀ L, L ∈ Fk ↔ Module.finrank F L.submodule = k ∧ P ∉ L ∧ W ≤ L) →
      Module.finrank F W.submodule = k → Fk.card = 1 := fun k Fk hFk hk ↦ by
    rw [show Fk = {W} from Finset.ext fun L ↦ by
      simp only [hFk, Finset.mem_singleton]
      exact ⟨fun ⟨hd, _, hl⟩ ↦ Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hl)
          (hk.trans hd.symm)).symm, by rintro rfl; exact ⟨hk, hPW, le_rfl⟩⟩, Finset.card_singleton]
  rcases (by omega : Module.finrank F W.submodule = 1 ∨ Module.finrank F W.submodule = 2) with
    hd1 | hd2
  · have hinf : W.submodule ⊓ P.submodule = ⊥ := by_contra fun hne ↦ by
      have h1 := Submodule.finrank_mono (inf_le_right : W.submodule ⊓ P.submodule ≤ P.submodule)
      have h0 := Submodule.finrank_eq_zero.not.mpr hne
      rw [Projectivization.finrank_submodule] at h1
      exact hPnle ((Submodule.eq_of_le_of_finrank_eq (inf_le_right : W.submodule ⊓ P.submodule ≤
        P.submodule) (by rw [Projectivization.finrank_submodule]; omega)).symm ▸ inf_le_left)
    have hdim : Module.finrank F ↥(W.submodule ⊔ P.submodule) = 2 := by
      have hm := Submodule.finrank_sup_add_finrank_inf_eq W.submodule P.submodule
      rwa [hinf, finrank_bot, add_zero, hd1, Projectivization.finrank_submodule] at hm
    let T := Finset.univ.filter (fun H : Submodule F (Fin 3 → F) ↦ W.submodule ≤ H ∧
      H ≤ (⊤ : Submodule F (Fin 3 → F)) ∧ Module.finrank F H = Module.finrank F W.submodule + 1)
    have hbij : F₂.card = (T.erase (W.submodule ⊔ P.submodule)).card :=
      Finset.card_bij (fun L _ ↦ L.submodule)
        (fun L hL ↦ let ⟨h2, hPL, hWL⟩ := (hF₂ L).mp hL; Finset.mem_erase.mpr
          ⟨fun he ↦ (mem_iff_submodule_le P L).not.mp hPL (he ▸ le_sup_right),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Projectivization.Subspace.submodule.monotone hWL, le_top, by rw [h2, hd1]⟩⟩)
        (fun _ _ _ _ h ↦ Projectivization.Subspace.submodule.injective h)
        (fun H hH ↦ by
          simp only [Finset.mem_erase, T, Finset.mem_filter, Finset.mem_univ, true_and] at hH
          have hs := Projectivization.Subspace.submodule.apply_symm_apply H
          refine ⟨H.projectivization, (hF₂ _).mpr ⟨by rw [hs, hH.2.2.2, hd1], fun hp ↦ hH.1
            (Submodule.eq_of_le_of_finrank_eq (sup_le hH.2.1 (hs ▸
              (mem_iff_submodule_le P _).mp hp)) (hdim.trans (by rw [hH.2.2.2, hd1]))).symm,
            by rw [← Projectivization.Subspace.submodule.le_iff_le, hs]; exact hH.2.1⟩, hs⟩)
    rw [show F₂.card = Fintype.card F by
      rw [hbij, Finset.card_erase_of_mem (by simp [T, hd1, hdim])]
      dsimp only [T]; rw [Submodule.card_le_and_le_and_finrank_eq (le_top : W.submodule ≤ ⊤) 1,
        finrank_top, Module.finrank_fin_fun, hd1, show 3 - 1 = 2 by rfl, qBinom_two_one,
        Nat.add_sub_cancel], huniq 1 F₁ hF₁ hd1]; push_cast; ring
  · have he : F₁.card = 0 := Finset.card_eq_zero.mpr <| Finset.eq_empty_of_forall_notMem fun _ hL ↦
      by obtain ⟨_, _, hl⟩ := (hF₁ _).mp hL
         have := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hl); omega
    rw [huniq 2 F₂ hF₂ hd2, he]; push_cast; ring

private lemma betaCount_eq_line_point_altSum_pg_two {F : Type*} [Field F] [Fintype F]
    (P : PG 2 F) (G : Multiset (PG 2 F)) {s : ℕ} (hs : 1 ≤ s) [DecidableEq (PG 2 F)]
    (L₂ : Finset (Projectivization.Subspace F (Fin 3 → F)))
    (hL₂ : ∀ W, W ∈ L₂ ↔ Module.finrank F W.submodule = 2 ∧ P ∉ W)
    (Qne : Finset (PG 2 F)) (hQne : ∀ Q, Q ∈ Qne ↔ Q ≠ P) :
    (betaCount P G s : ℝ) = (∑ L ∈ L₂, ((multisetSubspaceCount G L).choose s : ℝ)) -
      ((Fintype.card F : ℝ) - 1) * (∑ Q ∈ Qne, ((G.count Q).choose s : ℝ)) := by
  classical
  have _ : Finite (Projectivization.Subspace F (Fin 3 → F)) := finite_subspace
  have _ : Fintype (Projectivization.Subspace F (Fin 3 → F)) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := exists_enumeration_fin G
  let spanI (I : Finset (Fin G.card)) :=
    Projectivization.Subspace.span (g '' (I : Set (Fin G.card)))
  let M := ((Finset.univ : Finset (Fin G.card)).powersetCard s).filter (fun I ↦ P ∉ spanI I)
  let L₁ := Finset.univ.filter
    (fun W : Projectivization.Subspace F (Fin 3 → F) ↦ Module.finrank F W.submodule = 1 ∧ P ∉ W)
  have hpt : (∑ Q ∈ Qne, ((G.count Q).choose s : ℝ)) =
      ∑ W ∈ L₁, ((multisetSubspaceCount G W).choose s : ℝ) :=
    Finset.sum_bij (fun Q _ ↦ Projectivization.Subspace.span {Q})
      (fun Q hQ ↦ by simp only [L₁, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_span_singleton_iff_eq_pg]; exact ⟨Projectivization.Subspace.submodule_span_singleton Q ▸
        Projectivization.finrank_submodule Q, Ne.symm ((hQne Q).mp hQ)⟩)
      (fun _ _ _ _ h ↦ Projectivization.submodule_injective (by
        simpa [Projectivization.Subspace.submodule_span_singleton] using
          congr_arg Projectivization.Subspace.submodule h))
      (fun W hW ↦ by
        obtain ⟨Q, hQ⟩ := exists_projectivization_eq_submodule (Finset.mem_filter.mp hW).2.1
        have hWQ : W = Projectivization.Subspace.span {Q} :=
          Projectivization.Subspace.submodule.injective
            (by rw [Projectivization.Subspace.submodule_span_singleton, hQ])
        exact ⟨Q, (hQne Q).mpr fun hQP ↦ (Finset.mem_filter.mp hW).2.2
          (hWQ ▸ hQP ▸ Projectivization.Subspace.subset_span _ rfl), hWQ.symm⟩)
      (fun Q _ ↦
        congrArg (fun n ↦ (n.choose s : ℝ)) (multisetSubspaceCount_span_singleton G Q).symm)
  have hswap (Fk : Finset (Projectivization.Subspace F (Fin 3 → F))) (hFk : ∀ W ∈ Fk, P ∉ W) :
      (∑ W ∈ Fk, ((multisetSubspaceCount G W).choose s : ℝ)) =
        ∑ I ∈ M, ((Fk.filter (spanI I ≤ ·)).card : ℝ) := by
    rw [Finset.sum_congr rfl fun W hW ↦ show ((multisetSubspaceCount G W).choose s : ℝ) =
        ((M.filter (fun I ↦ spanI I ≤ W)).card : ℝ) from by
      conv_lhs =>
        rw [multisetSubspaceCount_def, ← hg, Multiset.filter_map, Multiset.card_map,
          ← Finset.filter_val, Finset.card_val, ← Finset.card_powersetCard]
      congr 2; ext I
      simp only [M, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.subset_iff, spanI, Projectivization.Subspace.span_le_subspace_iff,
        Set.image_subset_iff]
      exact ⟨fun ⟨h, hc⟩ ↦ ⟨⟨⟨fun _ _ ↦ trivial, hc⟩, fun hp ↦ hFk W hW
          ((Projectivization.Subspace.span_le_subspace_iff.mpr (Set.image_subset_iff.mpr h)) hp)⟩,
          fun _ hi ↦ h hi⟩, fun ⟨⟨⟨_, hc⟩, _⟩, h⟩ ↦ ⟨fun _ hi ↦ h hi, hc⟩⟩]
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hpt, hswap L₂ fun W hW ↦ ((hL₂ W).mp hW).2, hswap L₁ fun W hW ↦ (Finset.mem_filter.mp hW).2.2,
    Finset.mul_sum, ← Finset.sum_sub_distrib, betaCount_eq_card_powersetCard_univ g P hg s,
    Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by
    have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2; omega : 0 < I.card)
  exact line_sub_point_altCount_pg_two P (spanI I) (by
    simpa [Projectivization.finrank_submodule] using Submodule.finrank_mono
      ((mem_iff_submodule_le (g i₀) (spanI I)).mp
        (Projectivization.Subspace.subset_span _ ⟨i₀, hi₀, rfl⟩)))
    (Finset.mem_filter.mp hI).2 (L₂.filter (spanI I ≤ ·)) (L₁.filter (spanI I ≤ ·))
    (fun _ ↦ by simp [hL₂, and_assoc]) (fun _ ↦ by simp [L₁, and_assoc])

private lemma sum_betaCount_div_choose_eq_line_point_pg_two {F : Type*} [Field F] [Fintype F]
    (P : PG 2 F) (G : Multiset (PG 2 F)) (hPG : P ∈ G) (hG : 3 ≤ G.card)
    [DecidableEq (PG 2 F)] :
    (∑ s ∈ Finset.Icc 1 (G.card - 1), (betaCount P G s : ℝ) / ((G.card - 1).choose s : ℝ)) =
      (∑ᶠ L ∈ {W : Projectivization.Subspace F (Fin 3 → F) |
          Module.finrank F W.submodule = 2 ∧ P ∉ W},
        ((multisetSubspaceCount G L : ℝ) / ((G.card : ℝ) - (multisetSubspaceCount G L : ℝ)))) -
      ((Fintype.card F : ℝ) - 1) * (∑ᶠ Q ∈ {Q : PG 2 F | Q ≠ P},
        ((G.count Q : ℝ) / ((G.card : ℝ) - (G.count Q : ℝ)))) := by
  classical
  have _ : Finite (Projectivization.Subspace F (Fin 3 → F)) := finite_subspace
  have hF2 := Set.toFinite
    {W : Projectivization.Subspace F (Fin 3 → F) | Module.finrank F W.submodule = 2 ∧ P ∉ W}
  have hF1 := Set.toFinite {Q : PG 2 F | Q ≠ P}
  have hterm : ∀ s ∈ Finset.Icc 1 (G.card - 1),
      (betaCount P G s : ℝ) / ((G.card - 1).choose s : ℝ) =
      (∑ L ∈ hF2.toFinset, ((multisetSubspaceCount G L).choose s : ℝ) /
        ((G.card - 1).choose s : ℝ)) - ((Fintype.card F : ℝ) - 1) *
        (∑ Q ∈ hF1.toFinset, ((G.count Q).choose s : ℝ) / ((G.card - 1).choose s : ℝ)) :=
    fun s hs ↦ by
      rw [betaCount_eq_line_point_altSum_pg_two P G (Finset.mem_Icc.mp hs).1 hF2.toFinset
        (fun _ ↦ by simp) hF1.toFinset (fun _ ↦ by simp)]
      simp only [sub_div, mul_div_assoc, Finset.sum_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    finsum_mem_eq_finite_toFinset_sum _ hF2, finsum_mem_eq_finite_toFinset_sum _ hF1,
    Finset.sum_comm (s := Finset.Icc 1 (G.card - 1)),
    Finset.sum_comm (s := Finset.Icc 1 (G.card - 1))]
  have hGc : ((G.card - 1 : ℕ) : ℝ) + 1 = (G.card : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ G.card), Nat.cast_one]; ring
  refine congrArg₂ (· - ((Fintype.card F : ℝ) - 1) * ·)
    (Finset.sum_congr rfl fun L hLm ↦ ?_) (Finset.sum_congr rfl fun Q hQm ↦ ?_)
  · have hm : multisetSubspaceCount G L ≤ G.card - 1 := by
      rw [multisetSubspaceCount_def]
      exact Nat.le_pred_of_lt (Multiset.card_lt_card (lt_of_le_of_ne (Multiset.filter_le _ G)
        fun heq ↦ (hF2.mem_toFinset.mp hLm).2 (Multiset.mem_filter.mp (heq ▸ hPG)).2))
    rw [sum_Icc_one_choose_div_choose (by omega) hm, hGc]
  · have hm : G.count Q ≤ G.card - 1 := by
      rw [← Multiset.count_erase_of_ne (hF1.mem_toFinset.mp hQm) G]
      exact (Multiset.count_le_card Q (G.erase P)).trans_eq (Multiset.card_erase_of_mem hPG)
    rw [sum_Icc_one_choose_div_choose (by omega) hm, hGc]

/-! ### 3. Point and Line Sums in $\mathrm{PG}(2, F)$ and Exact Formula -/

private lemma card_units_lin_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u v : F) :
    (Finset.univ.filter (fun x : Fˣ ↦ u + v * (x : F) = 0)).card =
      if v = 0 then (if u = 0 then Fintype.card F - 1 else 0) else if u = 0 then 0 else 1 := by
  by_cases hv : v = 0
  · subst hv; by_cases hu : u = 0 <;> simp [hu, Fintype.card_units]
  · by_cases hu : u = 0
    · subst hu; simp [hv, Units.ne_zero]
    · let r : Fˣ := Units.mk0 (-u / v) (div_ne_zero (neg_ne_zero.mpr hu) hv)
      rw [show Finset.univ.filter (fun x : Fˣ ↦ u + v * (x : F) = 0) = {r} from Finset.ext fun x ↦
        ⟨fun hx ↦ Finset.mem_singleton.mpr (Units.ext (mul_left_cancel₀ hv (by
          rw [show (r : F) = -u / v from rfl, mul_div_cancel₀ _ hv]
          exact eq_neg_of_add_eq_zero_right (Finset.mem_filter.mp hx).2))),
          fun hx ↦ by rw [Finset.mem_singleton.mp hx]; simp [r, mul_div_cancel₀ _ hv]⟩,
        Finset.card_singleton]; simp [hv, hu]

private def lineFromTail2 {F : Type*} [Field F] (a₁ a₂ : F) :
    Projectivization.Subspace F (Fin 3 → F) := coordHyperplane ![1, a₁, a₂]

private lemma lineFromTail2_mem_lines {F : Type*} [Field F] (a₁ a₂ : F) :
    Module.finrank F (lineFromTail2 a₁ a₂).submodule = 2 ∧
      fundamentalPoint 2 F 0 ∉ lineFromTail2 a₁ a₂ := by
  have hH : IsHyperplane (lineFromTail2 a₁ a₂) := isHyperplane_coordHyperplane_iff.mpr
    fun h0 ↦ one_ne_zero (α := F) (by simpa using congr_fun h0 0)
  rw [isHyperplane_iff, Module.finrank_fin_fun] at hH
  exact ⟨by omega, by rw [lineFromTail2,
    fundamentalPoint_mem_coordHyperplane_iff]; exact one_ne_zero⟩

private lemma card_filter_supportStratum_sum {F : Type*} [Field F] (S₁ S₂ S₃ S : Finset (PG 2 F))
    (h1 : ∀ Q, Q ∈ S₁ ↔ Q ∈ S ∧ supportSize Q = 1) (h2 : ∀ Q, Q ∈ S₂ ↔ Q ∈ S ∧ supportSize Q = 2)
    (h3 : ∀ Q, Q ∈ S₃ ↔ Q ∈ S ∧ supportSize Q = 3) : S₁.card + S₂.card + S₃.card = S.card := by
  classical
  rw [show S = (S₁ ∪ S₂) ∪ S₃ from Finset.ext fun Q ↦ by
      have hlo := one_le_supportSize Q; have hhi := supportSize_le Q
      simp only [Finset.mem_union, h1, h2, h3]; rcases (by omega : supportSize Q = 1 ∨
        supportSize Q = 2 ∨ supportSize Q = 3) with hs | hs | hs <;> simp [hs],
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b ↦ by
      simp only [Finset.mem_union, h1, h2] at a; rw [h3] at b; omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b ↦ by
      rw [h1] at a; rw [h2] at b; omega)]

private lemma card_line_eq_add_one {F : Type*} [Field F] [Fintype F]
    (W : Projectivization.Subspace F (Fin 3 → F)) (hW : Module.finrank F W.submodule = 2)
    (S : Finset (PG 2 F)) (hS : ∀ Q, Q ∈ S ↔ Q ∈ W) : S.card = Fintype.card F + 1 := by
  classical
  let T := Finset.univ.filter (fun H : Submodule F (Fin 3 → F) ↦
    ⊥ ≤ H ∧ H ≤ W.submodule ∧ Module.finrank F H = Module.finrank F (⊥ : Submodule F (Fin 3 →
      F)) + 1)
  rw [show S.card = T.card from Finset.card_bij (fun Q _ ↦ Q.submodule)
    (fun Q hQ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le,
      (mem_iff_submodule_le Q W).mp ((hS Q).mp hQ), by simp [Projectivization.finrank_submodule]⟩)
    (fun _ _ _ _ h ↦ Projectivization.submodule_injective h) (fun H hH ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, finrank_bot, zero_add] at hH
      obtain ⟨Q, hQ⟩ := exists_projectivization_eq_submodule hH.2.2
      exact ⟨Q, (hS Q).mpr ((mem_iff_submodule_le Q W).mpr (hQ ▸ hH.2.1)), hQ⟩),
    Submodule.card_le_and_le_and_finrank_eq (bot_le : ⊥ ≤ W.submodule) 1, hW, finrank_bot,
    tsub_zero, qBinom_two_one]

private lemma multisetSubspaceCount_lineFromTail2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (w₁ w₂ w₃ : ℕ) (a₁ a₂ : F) :
    multisetSubspaceCount (planarStrataMultiset F w₁ w₂ w₃) (lineFromTail2 a₁ a₂) =
      let q := Fintype.card F
      if a₁ = 0 then if a₂ = 0 then 2 * w₁ + (q - 1) * w₂ else w₁ + w₂ + (q - 1) * w₃
      else if a₂ = 0 then w₁ + w₂ + (q - 1) * w₃ else 3 * w₂ + (q - 2) * w₃ := by
  classical
  have _ : Fintype (PG 2 F) := Fintype.ofFinite _
  let W := lineFromTail2 a₁ a₂
  have hstrata : multisetSubspaceCount (planarStrataMultiset F w₁ w₂ w₃) W =
      w₁ * ((supportStratum 2 F 1).filter (· ∈ W)).card +
        w₂ * ((supportStratum 2 F 2).filter (· ∈ W)).card +
        w₃ * ((supportStratum 2 F 3).filter (· ∈ W)).card := by
    simp only [multisetSubspaceCount_def, planarStrataMultiset_eq_sum, Multiset.filter_add,
      Multiset.filter_nsmul, Multiset.card_add, Multiset.card_nsmul, ← Finset.filter_val,
      Finset.card_val]
  have hwt1 : ((supportStratum 2 F 1).filter (· ∈ W)).card =
      (if a₁ = 0 then 1 else 0) + (if a₂ = 0 then 1 else 0) := by
    rw [show (supportStratum 2 F 1).filter (· ∈ W) =
        (Finset.univ.filter (fundamentalPoint 2 F · ∈ W)).image (fundamentalPoint 2 F) from
      Finset.ext fun _ ↦ by simp only [Finset.mem_filter, mem_supportStratum_iff,
        supportSize_eq_one_iff, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]; exact
        ⟨fun ⟨⟨i, hi⟩, hQ⟩ ↦ ⟨i, hi ▸ hQ, hi⟩, fun ⟨i, hQ, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hQ⟩⟩,
      Finset.card_image_of_injective _ (injective_fundamentalPoint 2 F), Finset.card_filter,
      Fin.sum_univ_three]; simp [W, lineFromTail2, fundamentalPoint_mem_coordHyperplane_iff]
  have hwt2 : ((supportStratum 2 F 2).filter (· ∈ W)).card =
      (if a₁ = 0 then 0 else 1) + (if a₂ = 0 then (if a₁ = 0 then Fintype.card F - 1 else 0)
         else if a₁ = 0 then 0 else 1) + (if a₂ = 0 then 0 else 1) := by
    let S₁₂ : Finset (PG 2 F) := Finset.univ.image planarSidePoint12
    let S₂₃ : Finset (PG 2 F) := Finset.univ.image planarSidePoint23
    let S₁₃ : Finset (PG 2 F) := Finset.univ.image planarSidePoint13
    have hS2 : supportStratum 2 F 2 = (S₁₂ ∪ S₂₃) ∪ S₁₃ := Finset.ext fun Q ↦ by
      simp only [Finset.mem_union, S₁₂, S₂₃, S₁₃, Finset.mem_image, Finset.mem_univ, true_and,
        mem_supportStratum_iff]
      refine ⟨fun hs2 ↦ ?_, fun h ↦ by
        rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
        · exact supportSize_eq_two_iff.mpr ⟨0, 1, by decide, planarSidePoint12_mem_edgeInterior _⟩
        · exact supportSize_eq_two_iff.mpr ⟨1, 2, by decide, planarSidePoint23_mem_edgeInterior _⟩
        · exact supportSize_eq_two_iff.mpr ⟨0, 2, by decide, planarSidePoint13_mem_edgeInterior _⟩⟩
      obtain ⟨i, j, hij, hQE⟩ := supportSize_eq_two_iff.mp hs2
      rcases mem_simplexEdges_pg_two_iff.mp (mem_simplexEdges_iff.mpr
          ⟨i, j, hij, (mem_edgeInterior_iff.mp hQE).1⟩) with ⟨_, rfl⟩ | h01 | h12 | h02
      · rw [supportSize_fundamentalPoint] at hs2; omega
      · exact Or.inl (Or.inl (Set.mem_range.mp ((range_planarSidePoint12 (F := F)).symm ▸ h01)))
      · exact Or.inl (Or.inr (Set.mem_range.mp ((range_planarSidePoint23 (F := F)).symm ▸ h12)))
      · exact Or.inr (Set.mem_range.mp ((range_planarSidePoint13 (F := F)).symm ▸ h02))
    have hd12 : Disjoint S₁₂ S₂₃ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hb⟩
      exact planarSidePoint12_ne_planarSidePoint23 _ _ hb.symm
    have hd13 : Disjoint (S₁₂ ∪ S₂₃) S₁₃ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
      · exact planarSidePoint12_ne_planarSidePoint13 _ _ h
      · exact planarSidePoint23_ne_planarSidePoint13 _ _ h
    have hlin (g : Fˣ → PG 2 F) (u v : F) (hg : ∀ x, g x ∈ W ↔ u + v * (x : F) = 0) :
        (Finset.univ.filter (g · ∈ W)).card = if v = 0 then (if u = 0 then Fintype.card F - 1
          else 0) else if u = 0 then 0 else 1 := by
      simpa only [hg] using card_units_lin_eq_zero u v
    rw [hS2, Finset.filter_union, Finset.card_union_of_disjoint
        (hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_union, Finset.card_union_of_disjoint
        (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_image, Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ (fun _ _ ↦ planarSidePoint12_inj.mp),
      Finset.card_image_of_injective _ (fun _ _ ↦ planarSidePoint23_inj.mp),
      Finset.card_image_of_injective _ (fun _ _ ↦ planarSidePoint13_inj.mp),
      hlin _ 1 (-a₁) (fun _ ↦ by rw [planarSidePoint12_def]; simp [W, lineFromTail2,
        mem_coordHyperplane_mk_iff, Fin.sum_univ_three]),
      hlin _ a₁ a₂ (fun _ ↦ by rw [planarSidePoint23_def]; simp [W, lineFromTail2,
        mem_coordHyperplane_mk_iff, Fin.sum_univ_three]),
      hlin _ 1 a₂ (fun _ ↦ by rw [planarSidePoint13_def]; simp [W, lineFromTail2,
        mem_coordHyperplane_mk_iff, Fin.sum_univ_three])]
    by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;> simp [ha1, ha2]
  have htot := card_filter_supportStratum_sum ((supportStratum 2 F 1).filter (· ∈ W))
    ((supportStratum 2 F 2).filter (· ∈ W)) ((supportStratum 2 F 3).filter (· ∈ W))
    (Finset.univ.filter (· ∈ W)) (fun _ ↦ by simp [mem_supportStratum_iff, and_comm])
    (fun _ ↦ by simp [mem_supportStratum_iff, and_comm])
    (fun _ ↦ by simp [mem_supportStratum_iff, and_comm])
  rw [card_line_eq_add_one W (lineFromTail2_mem_lines a₁ a₂).1 (Finset.univ.filter (· ∈ W))
    (fun _ ↦ by simp), hwt1, hwt2] at htot
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 := Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card F)
  have hq2 := Nat.sub_add_cancel hq
  have hwt3 : ((supportStratum 2 F 3).filter (· ∈ W)).card =
      if a₁ = 0 then (if a₂ = 0 then 0 else Fintype.card F - 1)
      else if a₂ = 0 then Fintype.card F - 1 else Fintype.card F - 2 := by
    by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;>
      simp only [ha1, ha2, ite_true, ite_false] at htot ⊢ <;> linarith
  rw [hstrata, hwt1, hwt2, hwt3]; by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;>
    simp [ha1, ha2] <;> ring

private lemma sum_linesAvoiding_eq {F : Type*} [Field F] [Fintype F]
    (hfin : Set.Finite {W : Projectivization.Subspace F (Fin 3 → F) |
      Module.finrank F W.submodule = 2 ∧ fundamentalPoint 2 F 0 ∉ W})
    (g : Projectivization.Subspace F (Fin 3 → F) → ℝ) :
    (∑ L ∈ hfin.toFinset, g L) = ∑ a : F × F, g (lineFromTail2 a.1 a.2) := by
  classical
  symm
  refine Finset.sum_bij (fun a _ ↦ lineFromTail2 a.1 a.2)
    (fun a _ ↦ hfin.mem_toFinset.mpr (lineFromTail2_mem_lines a.1 a.2))
    (fun a _ b _ h ↦ by
      obtain ⟨c, hc⟩ := coordHyperplane_eq_coordHyperplane_iff.mp h
      have hc1 : (c : F) = 1 := by simpa [Units.smul_def] using congr_fun hc 0
      exact Prod.ext (by simpa [Units.smul_def, hc1] using congr_fun hc 1)
        (by simpa [Units.smul_def, hc1] using congr_fun hc 2))
    (fun L hL ↦ by
      have h2 := (hfin.mem_toFinset.mp hL).1
      have hH : IsHyperplane L := by rw [isHyperplane_iff, Module.finrank_fin_fun]; omega
      obtain ⟨c, _, rfl⟩ := exists_coordHyperplane_of_isHyperplane hH
      have hc0 : c 0 ≠ 0 :=
        (fundamentalPoint_mem_coordHyperplane_iff 0).not.mp (hfin.mem_toFinset.mp hL).2
      exact ⟨((c 0)⁻¹ * c 1, (c 0)⁻¹ * c 2), Finset.mem_univ _,
        coordHyperplane_eq_coordHyperplane_iff.mpr ⟨Units.mk0 (c 0) hc0, funext fun i ↦ by
          fin_cases i <;> simp [Units.smul_def, ← mul_assoc, mul_inv_cancel₀ hc0]⟩⟩)
    (fun _ _ ↦ rfl)

private lemma finsum_lines_planarStrataMultiset {F : Type*} [Field F] [Fintype F]
    (w₁ w₂ w₃ : ℕ) (f : ℕ → ℝ) :
    (∑ᶠ L ∈ {W : Projectivization.Subspace F (Fin 3 → F) |
        Module.finrank F W.submodule = 2 ∧ fundamentalPoint 2 F 0 ∉ W},
        f (multisetSubspaceCount (planarStrataMultiset F w₁ w₂ w₃) L)) =
      let q := Fintype.card F
      f (2 * w₁ + (q - 1) * w₂) + 2 * ((q - 1 : ℕ) : ℝ) * f (w₁ + w₂ + (q - 1) * w₃) +
        (((q - 1) ^ 2 : ℕ) : ℝ) * f (3 * w₂ + (q - 2) * w₃) := by
  classical
  have _ : Finite (Projectivization.Subspace F (Fin 3 → F)) := finite_subspace
  have hfin := Set.toFinite {W : Projectivization.Subspace F (Fin 3 → F) |
    Module.finrank F W.submodule = 2 ∧ fundamentalPoint 2 F 0 ∉ W}
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, sum_linesAvoiding_eq hfin, Fintype.sum_prod_type]
  let q := Fintype.card F
  let c₀ := f (2 * w₁ + (q - 1) * w₂); let c₁ := f (w₁ + w₂ + (q - 1) * w₃)
  let c₂ := f (3 * w₂ + (q - 2) * w₃)
  have hstep : ∀ (g : F → ℝ) (c : ℝ), (∀ x : F, x ≠ 0 → g x = c) →
      (∑ x : F, g x) = g 0 + ((q - 1 : ℕ) : ℝ) * c := fun g c hc ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), Finset.sum_congr rfl (g := fun _ ↦ c)
      fun x hx ↦ hc x (Finset.mem_erase.mp hx).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, nsmul_eq_mul]
  have hinner (a₁ : F) : (∑ a₂ : F, f (multisetSubspaceCount (planarStrataMultiset F w₁ w₂ w₃)
        (lineFromTail2 a₁ a₂))) = if a₁ = 0 then c₀ + ((q - 1 : ℕ) : ℝ) * c₁
      else c₁ + ((q - 1 : ℕ) : ℝ) * c₂ := by
    simp_rw [multisetSubspaceCount_lineFromTail2]
    by_cases ha1 : a₁ = 0 <;> simp only [ha1, ite_true, ite_false]
    · rw [hstep _ c₁ fun _ h ↦ congrArg f (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h)]; simp [c₀, q]
    · rw [hstep _ c₂ fun _ h ↦ congrArg f (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h)]; simp [c₁, q]
  simp_rw [hinner]
  rw [hstep _ (c₁ + ((q - 1 : ℕ) : ℝ) * c₂) fun _ h ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
  simp; ring

private lemma finsum_points_planarStrataMultiset {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 2 F)] (w₁ w₂ w₃ : ℕ) (f : ℕ → ℝ) :
    (∑ᶠ Q ∈ {Q : PG 2 F | Q ≠ fundamentalPoint 2 F 0},
        f ((planarStrataMultiset F w₁ w₂ w₃).count Q)) =
      2 * f w₁ + 3 * ((Fintype.card F - 1 : ℕ) : ℝ) * f w₂ +
        (((Fintype.card F - 1) ^ 2 : ℕ) : ℝ) * f w₃ := by
  have _ : Fintype (PG 2 F) := Fintype.ofFinite (PG 2 F)
  let P₀ := fundamentalPoint 2 F 0; let S₁ := (supportStratum 2 F 1).erase P₀
  let S₂ := supportStratum 2 F 2; let S₃ := supportStratum 2 F 3
  have hfin := Set.toFinite {Q : PG 2 F | Q ≠ P₀}
  have hconst (S : Finset (PG 2 F)) (w : ℕ)
      (hS : ∀ Q ∈ S, (planarStrataMultiset F w₁ w₂ w₃).count Q = w) :
      (∑ Q ∈ S, f ((planarStrataMultiset F w₁ w₂ w₃).count Q)) = (S.card : ℝ) * f w := by
    rw [Finset.sum_congr rfl fun Q hQ ↦ congrArg f (hS Q hQ), Finset.sum_const, nsmul_eq_mul]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
    show hfin.toFinset = (S₁ ∪ S₂) ∪ S₃ from Finset.ext fun Q ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, S₁, S₂, S₃,
        Finset.mem_erase, mem_supportStratum_iff]
      by_cases hQ : Q = P₀
      · subst hQ; simp [P₀, supportSize_fundamentalPoint]
      · have h1 := one_le_supportSize Q; have h3 := supportSize_le Q; simp [hQ]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
      simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_erase, mem_supportStratum_iff] at h12 h3
      rcases h12 with ⟨_, h⟩ | h <;> omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [S₁, S₂, Finset.mem_erase, mem_supportStratum_iff] at h1 h2; omega),
    hconst S₁ w₁ (fun _ hQ ↦ by rw [count_planarStrataMultiset,
      ite_eq_left (mem_supportStratum_iff.mp (Finset.erase_subset _ _ hQ))]),
    hconst S₂ w₂ (fun _ hQ ↦ by rw [count_planarStrataMultiset,
      mem_supportStratum_iff.mp hQ]; simp),
    hconst S₃ w₃ (fun _ hQ ↦ by rw [count_planarStrataMultiset,
      mem_supportStratum_iff.mp hQ]; simp),
    show S₁.card = 2 by rw [Finset.card_erase_of_mem (mem_supportStratum_iff.mpr
      (supportSize_fundamentalPoint 2 F 0)), card_supportStratum 2 F (by decide)]; norm_num,
    show S₂.card = 3 * (Fintype.card F - 1) by
      rw [card_supportStratum 2 F (by decide)]; simp [Nat.choose],
    show S₃.card = (Fintype.card F - 1) ^ 2 by
      rw [card_supportStratum 2 F (by decide)]; simp [Nat.choose]]
  push_cast; ring

/-- **Exact finite-field recovery expectation for `planarStrataMultiset`**. -/
theorem multisetRecoveryExpectation_planarStrataMultiset (F : Type*) [Field F] [Fintype F]
    (w₁ : ℕ) (hw₁ : 1 ≤ w₁) (w₂ w₃ : ℕ) (i : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 F i) (planarStrataMultiset F w₁ w₂ w₃) =
      planarStrataExpectationFormula (Fintype.card F) w₁ w₂ w₃ := by
  classical
  rw [multisetRecoveryExpectation_planarStrataMultiset_congr F w₁ w₂ w₃ i 0]
  have hmem := fundamentalPoint_mem_planarStrataMultiset (F := F) hw₁ w₂ w₃ 0
  have hcard := card_planarStrataMultiset F w₁ w₂ w₃
  let N : ℝ := ((planarStrataMultiset F w₁ w₂ w₃).card : ℝ)
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta
      (Projectivization.Subspace.subset_span _ hmem),
    sum_betaCount_div_choose_eq_line_point_pg_two
      (fundamentalPoint 2 F 0) (planarStrataMultiset F w₁ w₂ w₃) hmem (by omega),
    finsum_lines_planarStrataMultiset (f := fun m : ℕ ↦ (m : ℝ) / (N - (m : ℝ))),
    finsum_points_planarStrataMultiset (f := fun m : ℕ ↦ (m : ℝ) / (N - (m : ℝ)))]
  dsimp only [N]; rw [hcard, planarStrataExpectationFormula_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  push_cast; rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_sub hq]; push_cast; ring

/-- Worst-case recovery expectation $M(w_1 \Omega_1 + w_2 \Omega_2 + w_3 \Omega_3)$. -/
theorem worstCaseRecoveryExpectation_planarStrataMultiset (F : Type*) [Field F] [Fintype F]
    (w₁ : ℕ) (hw₁ : 1 ≤ w₁) (w₂ w₃ : ℕ) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (planarStrataMultiset F w₁ w₂ w₃) =
      planarStrataExpectationFormula (Fintype.card F) w₁ w₂ w₃ :=
  worstCaseRecoveryExpectation_eq_of_const
    (multisetRecoveryExpectation_planarStrataMultiset F w₁ hw₁ w₂ w₃)

/-! ### 4. Asymptotics, Remark  Analysis, and Repaired Weights -/

private lemma planarStrataExpectationFormula_split {q a b c : ℝ} (hq : 2 ≤ q)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let w₁ := a * q ^ 2; let w₂ := b * q; let w₃ := c
    let n := 3 * w₁ + 3 * (q - 1) * w₂ + (q - 1) ^ 2 * w₃
    let D₁ := n - (2 * w₁ + (q - 1) * w₂); let D₂ := n - (w₁ + w₂ + (q - 1) * w₃)
    let D₃ := n - (3 * w₂ + (q - 2) * w₃); let D₄ := n - w₁; let D₅ := n - w₂; let D₆ := n - w₃
    planarStrataExpectationFormula q w₁ w₂ w₃ = 1 + (2 * w₁ + (q - 1) * w₂) / D₁ +
      2 * (q - 1) * n * (w₂ + (q - 1) * w₃) / (D₂ * D₄) +
      3 * (q - 1) ^ 2 * w₂ * (2 * w₂ + (q - 2) * w₃) / (D₃ * D₅) +
      (q - 1) ^ 2 * w₃ * (-3 * w₁ - (2 * q - 3) * w₃) / (D₃ * D₆) := by
  intro w₁ w₂ w₃ n D₁ D₂ D₃ D₄ D₅ D₆
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 ≤ q - 1 := by linarith
  have hqm2 : 0 ≤ q - 2 := by linarith
  have h34 : 0 ≤ 3 * q - 4 := by linarith
  have hD2 : D₂ ≠ 0 := ne_of_gt (by rw [show D₂ = 2 * a * q ^ 2 + (3 * q - 4) * b * q +
    (q - 1) * (q - 2) * c by dsimp only [D₂, n, w₁, w₂, w₃]; ring]; positivity)
  have hD3 : D₃ ≠ 0 := ne_of_gt (by rw [show D₃ = 3 * a * q ^ 2 + 3 * (q - 2) * b * q +
    ((q - 2) ^ 2 + (q - 1)) * c by dsimp only [D₃, n, w₁, w₂, w₃]; ring]; positivity)
  have hD4 : D₄ ≠ 0 := ne_of_gt (by rw [show D₄ = 2 * a * q ^ 2 + 3 * (q - 1) * b * q +
    (q - 1) ^ 2 * c by dsimp only [D₄, n, w₁, w₂, w₃]; ring]; positivity)
  have hD5 : D₅ ≠ 0 := ne_of_gt (by rw [show D₅ = 3 * a * q ^ 2 + (3 * q - 4) * b * q +
    (q - 1) ^ 2 * c by dsimp only [D₅, n, w₁, w₂, w₃]; ring]; positivity)
  have hD6 : D₆ ≠ 0 := ne_of_gt (by rw [show D₆ = 3 * a * q ^ 2 + 3 * (q - 1) * b * q +
    q * (q - 2) * c by dsimp only [D₆, n, w₁, w₂, w₃]; ring]; positivity)
  rw [planarStrataExpectationFormula_def]
  have hid1 : 2 * (q - 1) * (w₁ + w₂ + (q - 1) * w₃) / D₂ - (q - 1) * (2 * w₁ / D₄) =
      2 * (q - 1) * n * (w₂ + (q - 1) * w₃) / (D₂ * D₄) := by
    field_simp [hD2, hD4]; dsimp only [D₂, D₄]; ring
  have hid2 : (q - 1) ^ 2 * (3 * w₂ + (q - 2) * w₃) / D₃ - (q - 1) * (3 * (q - 1) * w₂ / D₅ +
      (q - 1) ^ 2 * w₃ / D₆) = 3 * (q - 1) ^ 2 * w₂ * (2 * w₂ + (q - 2) * w₃) / (D₃ * D₅) +
      (q - 1) ^ 2 * w₃ * (-3 * w₁ - (2 * q - 3) * w₃) / (D₃ * D₆) := by
    field_simp [hD3, hD5, hD6]; dsimp only [D₃, D₅, D₆, n]; ring
  dsimp only; linear_combination hid1 + hid2

private lemma tendsto_quad_div (a₂ a₁ a₀ b₂ b₁ b₀ : ℝ) (hb₂ : b₂ ≠ 0) :
    Filter.Tendsto (fun q : ℝ ↦ (a₂ * q ^ 2 + a₁ * q + a₀) / (b₂ * q ^ 2 + b₁ * q + b₀))
      Filter.atTop (nhds (a₂ / b₂)) := by
  have hi : Filter.Tendsto (fun q : ℝ ↦ q⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hd (c₂ c₁ c₀ : ℝ) : Filter.Tendsto (fun q : ℝ ↦ c₂ + c₁ * q⁻¹ + c₀ * q⁻¹ ^ 2)
      Filter.atTop (nhds c₂) := by
    simpa using ((tendsto_const_nhds (x := c₂)).add ((tendsto_const_nhds (x := c₁)).mul hi)).add
      ((tendsto_const_nhds (x := c₀)).mul (hi.pow 2))
  refine ((hd a₂ a₁ a₀).div (hd b₂ b₁ b₀) hb₂).congr' (Filter.eventually_atTop.2 ⟨1, fun q hq ↦ ?_⟩)
  have hq0 : q ≠ 0 := by linarith
  simp only [Pi.div_apply]; field_simp [hq0]

private lemma tendsto_planarStrataExpectationFormula_of_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Filter.Tendsto (fun q : ℝ ↦ (1 / 3 : ℝ) * planarStrataExpectationFormula q (a * q ^ 2)
        (b * q) c) Filter.atTop
      (nhds ((1 / 3 : ℝ) * (1 + (2 * a + b) / (a + 2 * b + c) +
        2 * (b + c) * (3 * a + 3 * b + c) / (2 * a + 3 * b + c) ^ 2 +
        (3 * b * (2 * b + c) - 3 * a * c) / (3 * a + 3 * b + c) ^ 2))) := by
  have hL1 : a + 2 * b + c ≠ 0 := by positivity
  have hL2 : 2 * a + 3 * b + c ≠ 0 := by positivity
  have hL3 : 3 * a + 3 * b + c ≠ 0 := by positivity
  have t1 := tendsto_quad_div (2 * a + b) (-b) 0 (a + 2 * b + c) (-(2 * b + 2 * c)) c hL1
  have t2a := tendsto_quad_div (2 * (b + c)) (-2 * (b + 2 * c)) (2 * c)
    (2 * a + 3 * b + c) (-(4 * b + 3 * c)) (2 * c) hL2
  have t2b := tendsto_quad_div (3 * a + 3 * b + c) (-(3 * b + 2 * c)) c
    (2 * a + 3 * b + c) (-(3 * b + 2 * c)) c hL2
  have t3a := tendsto_quad_div 3 (-6) 3 (3 * a + 3 * b + c) (-(6 * b + 3 * c)) (3 * c) hL3
  have t3b := tendsto_quad_div (b * (2 * b + c)) (-2 * b * c) 0
    (3 * a + 3 * b + c) (-(4 * b + 2 * c)) c hL3
  have t4a := tendsto_quad_div c (-2 * c) c (3 * a + 3 * b + c) (-(6 * b + 3 * c)) (3 * c) hL3
  have t4b := tendsto_quad_div (-3 * a) (-2 * c) (3 * c)
    (3 * a + 3 * b + c) (-(3 * b + 2 * c)) 0 hL3
  have htot := (tendsto_const_nhds (x := (1 / 3 : ℝ))).mul (((((tendsto_const_nhds
    (x := (1 : ℝ))).add t1).add (t2a.mul t2b)).add (t3a.mul t3b)).add (t4a.mul t4b))
  rw [show (1 / 3 : ℝ) * (1 + (2 * a + b) / (a + 2 * b + c) + 2 * (b + c) / (2 * a + 3 * b + c) *
      ((3 * a + 3 * b + c) / (2 * a + 3 * b + c)) + 3 / (3 * a + 3 * b + c) *
      (b * (2 * b + c) / (3 * a + 3 * b + c)) + c / (3 * a + 3 * b + c) *
      (-3 * a / (3 * a + 3 * b + c))) = (1 / 3 : ℝ) * (1 + (2 * a + b) / (a + 2 * b + c) +
      2 * (b + c) * (3 * a + 3 * b + c) / (2 * a + 3 * b + c) ^ 2 +
      (3 * b * (2 * b + c) - 3 * a * c) / (3 * a + 3 * b + c) ^ 2) by
    field_simp [hL1, hL2, hL3]; ring] at htot
  refine htot.congr' (Filter.eventually_atTop.2 ⟨2, fun q hq ↦ ?_⟩)
  dsimp only; rw [planarStrataExpectationFormula_split hq ha hb hc]; simp only [div_mul_div_comm]
  exact congrArg (1 / 3 * ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) rfl (congrArg₂ (· / ·) (by ring) (by ring)))
    (congrArg₂ (· / ·) (by ring) (by ring))) (congrArg₂ (· / ·) (by ring) (by ring)))
    (congrArg₂ (· / ·) (by ring) (by ring)))

private lemma eventually_finiteField_of_tendsto (P : ℝ → Prop) {a b c : ℕ} (ha : 1 ≤ a)
    (hP : ∀ᶠ q : ℝ in Filter.atTop,
      P ((1 / 3 : ℝ) * planarStrataExpectationFormula q (a * q ^ 2) (b * q) c)) :
    ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], Q₀ ≤ Fintype.card F → ∀ i : Fin 3,
      P ((1 / 3 : ℝ) * multisetRecoveryExpectation (fundamentalPoint 2 F i)
        (planarStrataMultiset F (a * (Fintype.card F) ^ 2) (b * Fintype.card F) c)) := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hP
  refine ⟨max 1 (Nat.ceil R), fun F _ _ hQ i ↦ ?_⟩
  rw [multisetRecoveryExpectation_planarStrataMultiset F _
    (Nat.mul_pos ha (Nat.pow_pos (le_trans (le_max_left _ _) hQ)))]; push_cast
  exact hR _ ((Nat.le_ceil R).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hQ)))

/-- Asymptotic limit $140634343 / 159324220 \approx 0.8826928$ for weights $(19 q^2, 18 q, 0)$. -/
theorem tendsto_planarStrata_19_18_0 :
    Filter.Tendsto (fun q : ℝ ↦ (1 / 3 : ℝ) * planarStrataExpectationFormula q (19 * q ^ 2)
        (18 * q) 0) Filter.atTop (nhds (140634343 / 159324220 : ℝ)) := by
  have h := tendsto_planarStrataExpectationFormula_of_pos (a := 19) (b := 18) (c := 0)
    (by norm_num) (by norm_num) (by norm_num); norm_num at h; exact h

/-- Exact asymptotic limit $140634343 / 159324220$ of $(19 q^2, 18 q, 0)$ is not $< 0.8822$. -/
theorem not_planarStrata_19_18_0_lt_08822 : ¬ ((140634343 : ℝ) / 159324220 < 0.8822) := by norm_num

/-- For large $q$, $(19 q^2, 18 q, 0)$ does not achieve normalized expectation $< 0.8822$. -/
theorem exists_not_planarStrata_19_18_0_lt_08822 :
    ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], Q₀ ≤ Fintype.card F → ∀ i : Fin 3,
      ¬ ((1 / 3 : ℝ) * multisetRecoveryExpectation (fundamentalPoint 2 F i)
        (planarStrataMultiset F (19 * (Fintype.card F) ^ 2) (18 * Fintype.card F) 0) <
        0.8822) := by
  refine eventually_finiteField_of_tendsto (fun x ↦ ¬ (x < 0.8822)) (a := 19) (b := 18) (c := 0)
    (by decide) ?_; push_cast
  exact (tendsto_planarStrata_19_18_0.eventually
    (eventually_gt_nhds (by norm_num : (0.8822 : ℝ) < 140634343 / 159324220))).mono
    fun _ ↦ not_lt_of_gt

/-- Exact $\mathbb{F}_2$ formula value for $(19 q^2, 18 q, 0)$: $639579 / 228475$. -/
theorem planarStrataExpectationFormula_19_18_0_two :
    planarStrataExpectationFormula 2 (19 * 2 ^ 2) (18 * 2) 0 = 639579 / 228475 := by
  rw [planarStrataExpectationFormula_def]; norm_num

/-- Concrete $\mathbb{F}_2$ (`ZMod 2`) evaluation witness matching $639579 / 228475$. -/
theorem multisetRecoveryExpectation_planarStrata_19_18_0_zmod_two (i : Fin 3) :
    multisetRecoveryExpectation (fundamentalPoint 2 (ZMod 2) i)
        (planarStrataMultiset (ZMod 2) (19 * 2 ^ 2) (18 * 2) 0) = 639579 / 228475 := by
  rw [multisetRecoveryExpectation_planarStrataMultiset (ZMod 2) _ (by decide), ZMod.card]
  norm_num [planarStrataExpectationFormula_def]

/-- Repaired integer weights $(5 q^2, 6 q, 0)$ converge to $355413 / 403172 \approx 0.8815419$. -/
theorem tendsto_planarStrata_5_6_0 :
    Filter.Tendsto (fun q : ℝ ↦ (1 / 3 : ℝ) * planarStrataExpectationFormula q (5 * q ^ 2)
        (6 * q) 0) Filter.atTop (nhds (355413 / 403172 : ℝ)) := by
  have h := tendsto_planarStrataExpectationFormula_of_pos (a := 5) (b := 6) (c := 0)
    (by norm_num) (by norm_num) (by norm_num); norm_num at h; exact h

/-- Exact asymptotic limit $355413 / 403172$ of $(5 q^2, 6 q, 0)$ is strictly below $0.8822$. -/
theorem planarStrata_5_6_0_lt_08822 : (355413 : ℝ) / 403172 < 0.8822 := by norm_num

/-- For large $q$, repaired weights $(5 q^2, 6 q, 0)$ achieve expectation $< 0.8822$. -/
theorem exists_planarStrata_5_6_0_lt_08822 :
    ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], Q₀ ≤ Fintype.card F → ∀ i : Fin 3,
      (1 / 3 : ℝ) * multisetRecoveryExpectation (fundamentalPoint 2 F i)
        (planarStrataMultiset F (5 * (Fintype.card F) ^ 2) (6 * Fintype.card F) 0) <
        0.8822 := by
  refine eventually_finiteField_of_tendsto (· < 0.8822) (a := 5) (b := 6) (c := 0) (by decide) ?_
  push_cast; exact tendsto_planarStrata_5_6_0.eventually
    (eventually_lt_nhds planarStrata_5_6_0_lt_08822)

/-- Near-optimal ratio $(23943 q^2, 22540 q, 10000)$ converges to
$18371727022638157035485131 / 20851138839182719826560221$. -/
theorem tendsto_planarStrata_optimal_approx :
    Filter.Tendsto (fun q : ℝ ↦ (1 / 3 : ℝ) * planarStrataExpectationFormula q (23943 * q ^ 2)
        (22540 * q) 10000) Filter.atTop
      (nhds (18371727022638157035485131 / 20851138839182719826560221 : ℝ)) := by
  have h := tendsto_planarStrataExpectationFormula_of_pos (a := 23943) (b := 22540) (c := 10000)
    (by norm_num) (by norm_num) (by norm_num); norm_num at h; exact h

/-- The exact limit of $(23943 q^2, 22540 q, 10000)$ lies in $(0.881089, 0.881091)$. -/
theorem planarStrata_optimal_approx_mem_Ioo :
    (0.881089 : ℝ) < 18371727022638157035485131 / 20851138839182719826560221 ∧
      (18371727022638157035485131 / 20851138839182719826560221 : ℝ) < 0.881091 := by
  constructor <;> norm_num

/-- For large $q$, $(23943 q^2, 22540 q, 10000)$ achieves expectation in $(0.881089, 0.881091)$. -/
theorem exists_planarStrata_optimal_approx_mem_Ioo :
    ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], Q₀ ≤ Fintype.card F → ∀ i : Fin 3,
      (0.881089 : ℝ) < (1 / 3 : ℝ) * multisetRecoveryExpectation (fundamentalPoint 2 F i)
          (planarStrataMultiset F (23943 * (Fintype.card F) ^ 2) (22540 * Fintype.card F)
            10000) ∧
        (1 / 3 : ℝ) * multisetRecoveryExpectation (fundamentalPoint 2 F i)
          (planarStrataMultiset F (23943 * (Fintype.card F) ^ 2) (22540 * Fintype.card F)
            10000) < 0.881091 := by
  refine eventually_finiteField_of_tendsto (fun x ↦ 0.881089 < x ∧ x < 0.881091)
    (a := 23943) (b := 22540) (c := 10000) (by decide) ?_; push_cast
  exact (tendsto_planarStrata_optimal_approx.eventually
    (eventually_gt_nhds planarStrata_optimal_approx_mem_Ioo.1)).and
    (tendsto_planarStrata_optimal_approx.eventually
    (eventually_lt_nhds planarStrata_optimal_approx_mem_Ioo.2))

end Papers.arxiv_2608_19550
