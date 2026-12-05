module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Krhac, Frederic P. Schuller,
   "High-resolution decomposition of canonical Hamiltonian systems", arXiv:2607.20740 (v1),
   https://arxiv.org/abs/2607.20740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20740.InterconnectionRefinement

/-!
# Source Erratum Counterexamples for Equation `(\ref{interD})` (`eq. 1005`)

This module formalizes the unamended interconnection subspace `unamendedInterconnectionDiracFiber`
(summing over all `\alpha \in \mathcal{I}` in the `-v_n` equation of `\label{interD}`) and proves on
the genuine `$N = 2$` canonical phase space `T^*(\mathbb{R} \times \mathbb{R})` that it fails
isotropy (`unamendedInterconnectionDirac_not_isotropic`) and fails to recover `\mathscr{D}_2`
(`unamendedInterconnectionDirac_not_eq_highResDirac`).

## Main declarations

- `Papers.«arxiv-2607.20740».unamendedInterconnectionDiracFiber`,
  `Papers.«arxiv-2607.20740».unamendedInterconnectionDirac_not_isotropic`,
  `Papers.«arxiv-2607.20740».unamendedInterconnectionDirac_not_eq_highResDirac`.

## Source correspondence

- `main.tex`: Section 4.4 (`\label{interD}`, `\label{totD}`),
  line 1005 (`eq. 1005`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Bundle Finset Manifold TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2607_20740

/-! ### Source erratum counterexamples (`eq. 1005` in `arXiv:2607.20740v1`) -/

section ErratumCounterexamples

variable {N : ℕ} {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (Q : Fin N → Type*) [∀ n, TopologicalSpace (Q n)] [∀ n, ChartedSpace (H n) (Q n)]
  [∀ n, IsManifold (I n) ∞ (Q n)]

/-- Predicate defining `unamendedInterconnectionDiracFiber` (`eq. 1005` in `arXiv:2607.20740v1`). -/
def unamendedInterconnectionDiracPred (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) : Prop :=
  (∀ n : Fin N,
    -(rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) =
      ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1) ∧
  (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
    (p α).2 = ∑ n : Fin N,
      subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n))

lemma unamendedInterconnectionDirac_zero_mem (z : SplitPhaseSpace I Q) :
    unamendedInterconnectionDiracPred I Q z 0 := by
  refine ⟨fun n ↦ ?_, fun α _ ↦ ?_⟩
  · calc
      -(rankOneCovectorEquiv I Q z n ((0 : TotalHighResPortFiber I Q z) (rankOneTotalIndex n)).1) =
          -(rankOneCovectorEquiv I Q z n 0) := rfl
      _ = 0 := by rw [(rankOneCovectorEquiv I Q z n).map_zero, neg_zero]
      _ = ∑ α : TotalMultiIndex N,
            subFactorCovectorPullback I Q z α.2 n ((0 : TotalHighResPortFiber I Q z) α).1 := by
          refine (Finset.sum_eq_zero fun α _ ↦ ?_).symm
          ext v
          rfl
  · refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
    have hflow0 : singleFactorFlow I Q (0 : TotalHighResPortFiber I Q z) n = 0 := rfl
    rw [hflow0, subFactorTangentPushforward_def]
    exact (mfderiv (cotangentModel (I n)) (subPhaseModel I α.2)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) α.2 ∘
        pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)).map_zero

lemma unamendedInterconnectionDirac_add_mem (z : SplitPhaseSpace I Q)
    {p q : TotalHighResPortFiber I Q z}
    (hp : unamendedInterconnectionDiracPred I Q z p)
    (hq : unamendedInterconnectionDiracPred I Q z q) :
    unamendedInterconnectionDiracPred I Q z (p + q) := by
  refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
  · calc
      -(rankOneCovectorEquiv I Q z n ((p + q) (rankOneTotalIndex n)).1) =
          -(rankOneCovectorEquiv I Q z n
            ((p (rankOneTotalIndex n)).1 + (q (rankOneTotalIndex n)).1)) := rfl
      _ = -(rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1 +
            rankOneCovectorEquiv I Q z n (q (rankOneTotalIndex n)).1) :=
          congrArg Neg.neg ((rankOneCovectorEquiv I Q z n).map_add _ _)
      _ = -(rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) +
            -(rankOneCovectorEquiv I Q z n (q (rankOneTotalIndex n)).1) :=
          neg_add _ _
      _ = (∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1) +
            ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (q α).1 :=
          congrArg₂ (· + ·) (hp.1 n) (hq.1 n)
      _ = ∑ α : TotalMultiIndex N,
            (subFactorCovectorPullback I Q z α.2 n (p α).1 +
              subFactorCovectorPullback I Q z α.2 n (q α).1) :=
          Finset.sum_add_distrib.symm
      _ = ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n ((p + q) α).1 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ext v
          rfl
  · calc
      ((p + q) α).2 = (p α).2 + (q α).2 := rfl
      _ = (∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n)) +
            ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q q n) :=
          congrArg₂ (· + ·) (hp.2 α hα) (hq.2 α hα)
      _ = ∑ n : Fin N,
            (subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) +
              subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q q n)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ n : Fin N,
            subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q (p + q) n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact ((mfderiv (cotangentModel (I n)) (subPhaseModel I α.2)
            (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) α.2 ∘
              pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)).map_add
            (singleFactorFlow I Q p n) (singleFactorFlow I Q q n)).symm

lemma unamendedInterconnectionDirac_smul_mem (z : SplitPhaseSpace I Q)
    (c : ℝ) {p : TotalHighResPortFiber I Q z}
    (hp : unamendedInterconnectionDiracPred I Q z p) :
    unamendedInterconnectionDiracPred I Q z (c • p) := by
  refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
  · calc
      -(rankOneCovectorEquiv I Q z n ((c • p) (rankOneTotalIndex n)).1) =
          -(rankOneCovectorEquiv I Q z n (c • (p (rankOneTotalIndex n)).1)) := rfl
      _ = -(c • rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) :=
          congrArg Neg.neg ((rankOneCovectorEquiv I Q z n).map_smul c _)
      _ = c • -(rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) :=
          (smul_neg c _).symm
      _ = c • ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1 :=
          congrArg (c • ·) (hp.1 n)
      _ = ∑ α : TotalMultiIndex N, c • subFactorCovectorPullback I Q z α.2 n (p α).1 :=
          Finset.smul_sum
      _ = ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n ((c • p) α).1 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ext v
          rfl
  · calc
      ((c • p) α).2 = c • (p α).2 := rfl
      _ = c • ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) :=
          congrArg (c • ·) (hp.2 α hα)
      _ = ∑ n : Fin N,
            c • subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) :=
          Finset.smul_sum
      _ = ∑ n : Fin N,
            subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q (c • p) n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact ((mfderiv (cotangentModel (I n)) (subPhaseModel I α.2)
            (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) α.2 ∘
              pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)).map_smul
            c (singleFactorFlow I Q p n)).symm

/-- The unamended interconnection subspace obtained by summing over **all**
`\alpha \in \mathcal{I}` (including `|\alpha| = 1`) on the right-hand side of `-v_n = \dots`,
as written literally in `eq. 1005` (`\label{interD}`) of `arXiv:2607.20740v1`. -/
def unamendedInterconnectionDiracFiber (z : SplitPhaseSpace I Q) :
    Submodule ℝ (TotalHighResPortFiber I Q z) where
  carrier := { p | unamendedInterconnectionDiracPred I Q z p }
  zero_mem' := unamendedInterconnectionDirac_zero_mem I Q z
  add_mem' := unamendedInterconnectionDirac_add_mem I Q z
  smul_mem' := unamendedInterconnectionDirac_smul_mem I Q z

private theorem totalMultiIndex_two_rank_two_unique
    (β : TotalMultiIndex 2) (hβ : 2 ≤ β.1.1) :
    β = ⟨⟨2, by decide, by decide⟩, ⟨![0, 1], by decide⟩⟩ := by
  have hβle : β.1.1 ≤ 2 := β.1.2.2
  rcases β with ⟨⟨r, hr1, hr2⟩, i⟩
  dsimp only at hβ hβle
  have hr : r = 2 := by omega
  subst hr
  ext
  · rfl
  · apply heq_of_eq
    ext a
    have hlt : (i.1 0).val < (i.1 1).val := i.2 Nat.zero_lt_one
    rcases h0 : i.1 0 with ⟨_ | _ | k, hk⟩ <;>
      rcases h1 : i.1 1 with ⟨_ | _ | m, hm⟩ <;>
      fin_cases a <;> simp_all <;> omega

private abbrev erratumI₂ : ∀ _ : Fin 2, ModelWithCorners ℝ ℝ ℝ := fun _ ↦ 𝓘(ℝ)

private abbrev erratumQ₂ : ∀ _ : Fin 2, Type := fun _ ↦ ℝ

private def erratumZ₀ : SplitPhaseSpace erratumI₂ erratumQ₂ :=
  fun _ ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (0 : ℝ →L[ℝ] ℝ)

private def erratumAlpha01 : TotalMultiIndex 2 :=
  ⟨⟨2, by decide, by decide⟩, ⟨![0, 1], by decide⟩⟩

private def erratumE01 :
    TangentSpace (subPhaseModel erratumI₂ erratumAlpha01.2)
      (pointSplit (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n))
        erratumAlpha01.2 erratumZ₀) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ) ∘L
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ × (ℝ →L[ℝ] ℝ)) (0 : Fin 2)

private def erratumF0 : TangentSpace (cotangentModel (erratumI₂ 0)) (erratumZ₀ 0) :=
  ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))

private def erratumWitnessV : TotalHighResPortFiber erratumI₂ erratumQ₂ erratumZ₀
  | ⟨⟨2, _, _⟩, i⟩ =>
    have hi : i = erratumAlpha01.2 :=
      eq_of_heq
        (Sigma.mk.inj_iff.mp
          (totalMultiIndex_two_rank_two_unique ⟨⟨2, by decide, by decide⟩, i⟩ (by omega))).2
    hi ▸
      (erratumE01, ∑ n : Fin 2, subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀
        erratumAlpha01.2 n (if n = 0 then erratumF0 else 0))
  | ⟨⟨1, _, _⟩, i⟩ =>
    let n0 := i.1 0
    have hi : i = rankOneMultiIndex n0 := by
      ext a
      fin_cases a
      rfl
    hi ▸
      ((rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n0).symm
          ((-(1 / 2 : ℝ)) •
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n0 erratumE01),
       fun _ : Fin 1 ↦ if n0 = 0 then erratumF0 else 0)
  | ⟨⟨0, h0, _⟩, _⟩ => absurd h0 (by omega)
  | ⟨⟨r + 3, _, h2⟩, _⟩ => absurd h2 (by omega)

private lemma erratumWitnessV_apply_alpha01 :
    erratumWitnessV erratumAlpha01 =
      (erratumE01, ∑ n : Fin 2, subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀
        erratumAlpha01.2 n (if n = 0 then erratumF0 else 0)) := by
  simp only [erratumWitnessV, erratumAlpha01]
  rfl

private lemma erratumWitnessV_apply_rankOne (n : Fin 2) :
    erratumWitnessV (rankOneTotalIndex n) =
      ((rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n).symm
          ((-(1 / 2 : ℝ)) •
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n erratumE01),
       fun _ : Fin 1 ↦ if n = 0 then erratumF0 else 0) := by
  simp only [erratumWitnessV, rankOneTotalIndex_def]
  rfl

private def erratumFSingle (n : Fin 2) :
    TangentSpace (cotangentModel (erratumI₂ n)) (erratumZ₀ n) :=
  (canonicalFlat (erratumI₂ n) (erratumQ₂ n) (erratumZ₀ n)).inverse
    (subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n erratumE01)

private def erratumWitnessP : TotalHighResPortFiber erratumI₂ erratumQ₂ erratumZ₀
  | ⟨⟨2, _, _⟩, i⟩ =>
    have hi : i = erratumAlpha01.2 :=
      eq_of_heq
        (Sigma.mk.inj_iff.mp
          (totalMultiIndex_two_rank_two_unique ⟨⟨2, by decide, by decide⟩, i⟩ (by omega))).2
    hi ▸
      (erratumE01, ∑ n : Fin 2, subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀
        erratumAlpha01.2 n (erratumFSingle n))
  | ⟨⟨1, _, _⟩, i⟩ =>
    let n0 := i.1 0
    have hi : i = rankOneMultiIndex n0 := by
      ext a
      fin_cases a
      rfl
    hi ▸ (0, fun _ : Fin 1 ↦ erratumFSingle n0)
  | ⟨⟨0, h0, _⟩, _⟩ => absurd h0 (by omega)
  | ⟨⟨r + 3, _, h2⟩, _⟩ => absurd h2 (by omega)

private lemma erratumWitnessP_apply_alpha01 :
    erratumWitnessP erratumAlpha01 =
      (erratumE01, ∑ n : Fin 2, subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀
        erratumAlpha01.2 n (erratumFSingle n)) := by
  simp only [erratumWitnessP, erratumAlpha01]
  rfl

private lemma erratumWitnessP_apply_rankOne (n : Fin 2) :
    erratumWitnessP (rankOneTotalIndex n) = (0, fun _ : Fin 1 ↦ erratumFSingle n) := by
  simp only [erratumWitnessP, rankOneTotalIndex_def]
  rfl

private lemma erratumWitnessV_fst_rankOne (n : Fin 2) :
    (erratumWitnessV (rankOneTotalIndex n)).1 =
      (rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n).symm
        ((-(1 / 2 : ℝ)) •
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n erratumE01) :=
  congrArg Prod.fst (erratumWitnessV_apply_rankOne n)

private lemma erratumWitnessP_fst_rankOne (n : Fin 2) :
    (erratumWitnessP (rankOneTotalIndex n)).1 = 0 :=
  congrArg Prod.fst (erratumWitnessP_apply_rankOne n)

private lemma erratumWitnessP_snd_rankOne (n : Fin 2) :
    (erratumWitnessP (rankOneTotalIndex n)).2 = fun _ : Fin 1 ↦ erratumFSingle n :=
  congrArg Prod.snd (erratumWitnessP_apply_rankOne n)

attribute [local irreducible] erratumWitnessV erratumWitnessP

private lemma erratum_rankOneCovectorEquiv_symm_const (n : Fin 2)
    (α : TangentSpace (cotangentModel (erratumI₂ n)) (erratumZ₀ n) →L[ℝ] ℝ)
    (v : TangentSpace (cotangentModel (erratumI₂ n)) (erratumZ₀ n)) :
    ((rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n).symm α) (fun _ : Fin 1 ↦ v) = α v :=
  rfl

private lemma erratum_rankOneCovectorEquiv_apply_symm (n : Fin 2)
    (α : TangentSpace (cotangentModel (erratumI₂ n)) (erratumZ₀ n) →L[ℝ] ℝ) :
    rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n
      ((rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n).symm α) = α :=
  (rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n).apply_symm_apply α

private lemma erratum_rankOneCovectorEquiv_zero :
    rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0 0 = 0 :=
  (rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0).map_zero

private lemma erratum_rankOnePortEquiv_fst (n : Fin 2)
    (x : HighResPortFiber erratumI₂ erratumQ₂ (rankOneTotalIndex n).2
      (pointSplit (fun m ↦ CotangentBundle (erratumI₂ m) (erratumQ₂ m))
        (rankOneTotalIndex n).2 erratumZ₀)) :
    (rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ n x).1 =
      rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n x.1 :=
  rfl

private lemma erratum_rankOnePortEquiv_snd_zero
    (x : HighResPortFiber erratumI₂ erratumQ₂ (rankOneTotalIndex 0).2
      (pointSplit (fun m ↦ CotangentBundle (erratumI₂ m) (erratumQ₂ m))
        (rankOneTotalIndex 0).2 erratumZ₀)) :
    (rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ 0 x).2 = x.2 ⟨0, Nat.zero_lt_one⟩ :=
  rfl

private lemma erratum_sum_rank_one_pullback
    (p : TotalHighResPortFiber erratumI₂ erratumQ₂ erratumZ₀) (n : Fin 2) :
    (∑ m : Fin 2, subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀
      (rankOneTotalIndex m).2 n (p (rankOneTotalIndex m)).1) =
    rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n (p (rankOneTotalIndex n)).1 :=
  sum_rank_one_subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ n p

private lemma erratum_mfderiv_split_merge_0 :
    (mfderiv (cotangentModel (erratumI₂ 0)) (subPhaseModel erratumI₂ erratumAlpha01.2)
      (pointSplit (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n))
        erratumAlpha01.2 ∘
        pointMerge (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n)) 0 erratumZ₀)
      (erratumZ₀ 0) erratumF0) ⟨0, by decide⟩ = erratumF0 := by
  rw [mfderiv_pointSplit_comp_pointMerge_apply (fun k ↦ cotangentModel (erratumI₂ k))
    (fun k ↦ CotangentBundle (erratumI₂ k) (erratumQ₂ k)) erratumAlpha01.2 0 erratumZ₀
    (erratumZ₀ 0) erratumF0 ⟨0, by decide⟩]
  rfl

private lemma erratumE01_subFactor_0 :
    subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0 erratumE01
      erratumF0 = 1 := by
  change (mfderiv (cotangentModel (erratumI₂ 0)) (subPhaseModel erratumI₂ erratumAlpha01.2)
    (pointSplit (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n))
      erratumAlpha01.2 ∘
      pointMerge (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n)) 0 erratumZ₀)
    (erratumZ₀ 0) erratumF0 ⟨0, by decide⟩).1 = 1
  rw [erratum_mfderiv_split_merge_0]
  rfl

private lemma erratumWitnessV_mem_unamended :
    erratumWitnessV ∈ unamendedInterconnectionDiracFiber erratumI₂ erratumQ₂ erratumZ₀ := by
  constructor
  · intro n
    have hsum2 :
        (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex 2 ↦ 2 ≤ β.1.1),
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ β.2 n
            (erratumWitnessV β).1) =
        subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n erratumE01 := by
      rw [Finset.sum_eq_single erratumAlpha01]
      · rw [erratumWitnessV_apply_alpha01]
      · intro β hβ hne
        exact absurd (totalMultiIndex_two_rank_two_unique β (Finset.mem_filter.mp hβ).2) hne
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot
    have hpos :
        rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n
          (erratumWitnessV (rankOneTotalIndex n)).1 =
            (-(1 / 2 : ℝ)) •
              subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n
                erratumE01 :=
      (congrArg (rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n)
        (erratumWitnessV_fst_rankOne n)).trans (erratum_rankOneCovectorEquiv_apply_symm n _)
    calc
      -(rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n
          (erratumWitnessV (rankOneTotalIndex n)).1) =
          -((-(1 / 2 : ℝ)) •
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n
              erratumE01) :=
        congrArg Neg.neg hpos
      _ = rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ n
            (erratumWitnessV (rankOneTotalIndex n)).1 +
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n
            erratumE01 := by
        rw [hpos]
        ext u
        simp only [neg_apply, smul_apply, smul_eq_mul, add_apply]
        ring
      _ = (∑ m : Fin 2, subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀
            (rankOneTotalIndex m).2 n (erratumWitnessV (rankOneTotalIndex m)).1) +
          (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex 2 ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ β.2 n
              (erratumWitnessV β).1) :=
        congrArg₂ (· + ·) (erratum_sum_rank_one_pullback erratumWitnessV n).symm hsum2.symm
      _ = ∑ α : TotalMultiIndex 2,
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ α.2 n
              (erratumWitnessV α).1 :=
        (sum_totalMultiIndex_split_rank_one
          (fun α : TotalMultiIndex 2 ↦
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ α.2 n
              (erratumWitnessV α).1)).symm
  · intro α hα
    have hα01 : α = erratumAlpha01 := totalMultiIndex_two_rank_two_unique α hα
    subst hα01
    rw [erratumWitnessV_apply_alpha01]
    dsimp only
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsnd : (erratumWitnessV (rankOneTotalIndex n)).2 =
        fun _ : Fin 1 ↦ if n = 0 then erratumF0 else 0 :=
      congrArg Prod.snd (erratumWitnessV_apply_rankOne n)
    have hf : singleFactorFlow erratumI₂ erratumQ₂ erratumWitnessV n =
        if n = 0 then erratumF0 else 0 := by
      rw [singleFactorFlow_def]
      exact congrFun hsnd ⟨0, Nat.zero_lt_one⟩
    exact congrArg
      (subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n) hf.symm

private lemma erratumWitnessV_pair_0 :
    (erratumWitnessV (rankOneTotalIndex 0)).1
      (erratumWitnessV (rankOneTotalIndex 0)).2 = -(1 / 2 : ℝ) := by
  have hp := erratumWitnessV_apply_rankOne 0
  have h1 : (erratumWitnessV (rankOneTotalIndex 0)).1 =
      (rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0).symm
        ((-(1 / 2 : ℝ)) •
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
            erratumE01) :=
    congrArg Prod.fst hp
  have h2 : (erratumWitnessV (rankOneTotalIndex 0)).2 =
      fun _ : Fin 1 ↦ if (0 : Fin 2) = 0 then erratumF0 else 0 :=
    congrArg Prod.snd hp
  have h12 : (erratumWitnessV (rankOneTotalIndex 0)).1
      (erratumWitnessV (rankOneTotalIndex 0)).2 =
      ((rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0).symm
        ((-(1 / 2 : ℝ)) •
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
            erratumE01))
        (fun _ : Fin 1 ↦ if (0 : Fin 2) = 0 then erratumF0 else 0) :=
    (congrFun (congrArg DFunLike.coe h1) _).trans (congrArg _ h2)
  refine h12.trans ((erratum_rankOneCovectorEquiv_symm_const 0 _ _).trans ?_)
  simp only [smul_apply, smul_eq_mul, ↓reduceIte, erratumE01_subFactor_0]
  norm_num

private lemma erratumWitnessV_pair_1 :
    (erratumWitnessV (rankOneTotalIndex 1)).1
      (erratumWitnessV (rankOneTotalIndex 1)).2 = 0 := by
  have hp := erratumWitnessV_apply_rankOne 1
  have h1 : (erratumWitnessV (rankOneTotalIndex 1)).1 =
      (rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 1).symm
        ((-(1 / 2 : ℝ)) •
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 1
            erratumE01) :=
    congrArg Prod.fst hp
  have h2 : (erratumWitnessV (rankOneTotalIndex 1)).2 =
      fun _ : Fin 1 ↦ (0 : TangentSpace (cotangentModel (erratumI₂ 1)) (erratumZ₀ 1)) :=
    congrArg Prod.snd hp
  have h12 : (erratumWitnessV (rankOneTotalIndex 1)).1
      (erratumWitnessV (rankOneTotalIndex 1)).2 =
      ((rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 1).symm
        ((-(1 / 2 : ℝ)) •
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 1
            erratumE01))
        (fun _ : Fin 1 ↦ (0 : TangentSpace (cotangentModel (erratumI₂ 1)) (erratumZ₀ 1))) :=
    (congrFun (congrArg DFunLike.coe h1) _).trans (congrArg _ h2)
  refine h12.trans ((erratum_rankOneCovectorEquiv_symm_const 1 _ 0).trans ?_)
  exact ((-(1 / 2 : ℝ)) •
    subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 1
      erratumE01).map_zero

private lemma erratumWitnessV_pair_01 :
    (erratumWitnessV erratumAlpha01).1
      (erratumWitnessV erratumAlpha01).2 = 1 := by
  have hp := erratumWitnessV_apply_alpha01
  have h1 : (erratumWitnessV erratumAlpha01).1 = erratumE01 := congrArg Prod.fst hp
  have h2 : (erratumWitnessV erratumAlpha01).2 =
      ∑ n : Fin 2, subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀
        erratumAlpha01.2 n (if n = 0 then erratumF0 else 0) :=
    congrArg Prod.snd hp
  have h12 : (erratumWitnessV erratumAlpha01).1
      (erratumWitnessV erratumAlpha01).2 =
      erratumE01
        (∑ n : Fin 2, subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀
          erratumAlpha01.2 n (if n = 0 then erratumF0 else 0)) :=
    (congrFun (congrArg DFunLike.coe h1) _).trans (congrArg _ h2)
  have hsum01 :
      (∑ n : Fin 2, subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀
        erratumAlpha01.2 n (if n = 0 then erratumF0 else 0)) =
      subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
        (if (0 : Fin 2) = 0 then erratumF0 else 0) +
      subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 1
        (if (1 : Fin 2) = 0 then erratumF0 else 0) :=
    Fin.sum_univ_two _
  have harg0 :
      (if (0 : Fin 2) = 0 then erratumF0 else
        (0 : TangentSpace (cotangentModel (erratumI₂ 0)) (erratumZ₀ 0))) = erratumF0 :=
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have harg1 :
      (if (1 : Fin 2) = 0 then erratumF0 else
        (0 : TangentSpace (cotangentModel (erratumI₂ 1)) (erratumZ₀ 1))) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hm0 :
      subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 1 0 = 0 :=
    (mfderiv (cotangentModel (erratumI₂ 1)) (subPhaseModel erratumI₂ erratumAlpha01.2)
      (pointSplit (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n))
        erratumAlpha01.2 ∘
        pointMerge (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n)) 1 erratumZ₀)
      (erratumZ₀ 1)).map_zero
  have hzero1 :
      erratumE01
        (subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 1
          (if (1 : Fin 2) = 0 then erratumF0 else 0)) = 0 :=
    (congrArg (fun v ↦ erratumE01
      (subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 1 v))
      harg1).trans ((congrArg erratumE01 hm0).trans erratumE01.map_zero)
  have hterm0_eq :
      erratumE01
        (subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
          (if (0 : Fin 2) = 0 then erratumF0 else 0)) =
      subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0 erratumE01
        erratumF0 :=
    congrArg (fun v ↦ erratumE01
      (subFactorTangentPushforward erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0 v))
      harg0
  refine (h12.trans (congrArg erratumE01 hsum01)).trans ?_
  rw [map_add, hterm0_eq, hzero1, add_zero]
  exact erratumE01_subFactor_0

private lemma erratumWitnessV_pair_sum :
    (∑ α : TotalMultiIndex 2, (erratumWitnessV α).1 (erratumWitnessV α).2) ≠ 0 := by
  have hpart2 :
      (∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex 2 ↦ 2 ≤ α.1.1),
        (erratumWitnessV α).1 (erratumWitnessV α).2) =
      (erratumWitnessV erratumAlpha01).1 (erratumWitnessV erratumAlpha01).2 := by
    rw [Finset.sum_eq_single erratumAlpha01]
    · intro α hα hne
      exact absurd (totalMultiIndex_two_rank_two_unique α (Finset.mem_filter.mp hα).2) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot
  have hpart1 :
      (∑ n : Fin 2, (erratumWitnessV (rankOneTotalIndex n)).1
        (erratumWitnessV (rankOneTotalIndex n)).2) =
      (erratumWitnessV (rankOneTotalIndex 0)).1 (erratumWitnessV (rankOneTotalIndex 0)).2 +
        (erratumWitnessV (rankOneTotalIndex 1)).1 (erratumWitnessV (rankOneTotalIndex 1)).2 :=
    Fin.sum_univ_two _
  have hsum_eq :
      (∑ α : TotalMultiIndex 2, (erratumWitnessV α).1 (erratumWitnessV α).2) =
      -(1 / 2 : ℝ) + 0 + 1 :=
    (sum_totalMultiIndex_split_rank_one _).trans
      (congrArg₂ (· + ·)
        (hpart1.trans (congrArg₂ (· + ·) erratumWitnessV_pair_0 erratumWitnessV_pair_1))
        (hpart2.trans erratumWitnessV_pair_01))
  rw [hsum_eq]
  norm_num

/-- **Erratum counterexample 1 (failure of isotropy for `eq. 1005`)**:
on the genuine `$N = 2$` canonical phase space `T^*(\mathbb{R} \times \mathbb{R})`,
`unamendedInterconnectionDiracFiber` is not isotropic
(`\sum_{\alpha \in \mathcal{I}} v_\alpha(z_\alpha) \ne 0`). -/
theorem unamendedInterconnectionDirac_not_isotropic :
    let I₂ : ∀ _ : Fin 2, ModelWithCorners ℝ ℝ ℝ := fun _ ↦ 𝓘(ℝ)
    let Q₂ : ∀ _ : Fin 2, Type := fun _ ↦ ℝ
    let z₀ : SplitPhaseSpace I₂ Q₂ := fun _ ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (0 : ℝ →L[ℝ] ℝ)
    ∃ v ∈ unamendedInterconnectionDiracFiber I₂ Q₂ z₀,
      (∑ α : TotalMultiIndex 2, (v α).1 (v α).2) ≠ 0 :=
  ⟨erratumWitnessV, erratumWitnessV_mem_unamended, erratumWitnessV_pair_sum⟩

/-- **Erratum counterexample 2 (failure of interconnection equivalence for `eq. 1005`)**:
on `T^*(\mathbb{R} \times \mathbb{R})`, there exists `p \in \mathscr{D}_{2, z_0}` that fails to
belong to the interconnected network formed with `unamendedInterconnectionDiracFiber`. -/
theorem unamendedInterconnectionDirac_not_eq_highResDirac :
    let I₂ : ∀ _ : Fin 2, ModelWithCorners ℝ ℝ ℝ := fun _ ↦ 𝓘(ℝ)
    let Q₂ : ∀ _ : Fin 2, Type := fun _ ↦ ℝ
    let z₀ : SplitPhaseSpace I₂ Q₂ := fun _ ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (0 : ℝ →L[ℝ] ℝ)
    ∃ p ∈ highResDiracFiber I₂ Q₂ z₀,
      ¬ ∃ u : TotalHighResPortFiber I₂ Q₂ z₀,
        u ∈ unamendedInterconnectionDiracFiber I₂ Q₂ z₀ ∧
        (∀ n : Fin 2,
          (rankOnePortEquiv I₂ Q₂ z₀ n (p (rankOneTotalIndex n)),
           rankOnePortEquiv I₂ Q₂ z₀ n (u (rankOneTotalIndex n))) ∈
            singleFactorOpenDiracFiber I₂ Q₂ z₀ n) ∧
        (∀ α : TotalMultiIndex 2, 2 ≤ α.1.1 →
          (p α, u α) ∈ higherRankJunctionDiracFiber I₂ Q₂ α.2
            (pointSplit (fun n ↦ CotangentBundle (I₂ n) (Q₂ n)) α.2 z₀)) := by
  change ∃ p ∈ highResDiracFiber erratumI₂ erratumQ₂ erratumZ₀,
    ¬ ∃ u : TotalHighResPortFiber erratumI₂ erratumQ₂ erratumZ₀,
      u ∈ unamendedInterconnectionDiracFiber erratumI₂ erratumQ₂ erratumZ₀ ∧
      (∀ n : Fin 2,
        (rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ n (p (rankOneTotalIndex n)),
         rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ n (u (rankOneTotalIndex n))) ∈
          singleFactorOpenDiracFiber erratumI₂ erratumQ₂ erratumZ₀ n) ∧
      (∀ α : TotalMultiIndex 2, 2 ≤ α.1.1 →
        (p α, u α) ∈ higherRankJunctionDiracFiber erratumI₂ erratumQ₂ α.2
          (pointSplit (fun n ↦ CotangentBundle (erratumI₂ n) (erratumQ₂ n)) α.2 erratumZ₀))
  have hinv : ∀ n : Fin 2, (canonicalFlat (erratumI₂ n) (erratumQ₂ n) (erratumZ₀ n)).IsInvertible :=
    fun n ↦ (CotangentBundle.isSymplectic_symplecticForm
      (I := erratumI₂ n) (M := erratumQ₂ n)).isNondegenerate.isInvertible_flat (erratumZ₀ n)
  have hflow : ∀ n : Fin 2, singleFactorFlow erratumI₂ erratumQ₂ erratumWitnessP n =
      erratumFSingle n := by
    intro n
    rw [singleFactorFlow_def]
    have hsnd : (erratumWitnessP (rankOneTotalIndex n)).2 = fun _ : Fin 1 ↦ erratumFSingle n :=
      congrArg Prod.snd (erratumWitnessP_apply_rankOne n)
    exact congrFun hsnd ⟨0, Nat.zero_lt_one⟩
  refine ⟨erratumWitnessP, ?_, ?_⟩
  · rw [mem_highResDiracFiber_iff]
    refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
    · rw [hflow n]
      have hself :
          canonicalFlat (erratumI₂ n) (erratumQ₂ n) (erratumZ₀ n) (erratumFSingle n) =
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n
              erratumE01 :=
        (hinv n).self_apply_inverse _
      rw [hself, sum_totalMultiIndex_split_rank_one]
      have h1 : (∑ m : Fin 2, subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀
          (rankOneTotalIndex m).2 n (erratumWitnessP (rankOneTotalIndex m)).1) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [erratumWitnessP_apply_rankOne m]
        change subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀
          (rankOneTotalIndex m).2 n 0 = 0
        rw [subFactorCovectorPullback_def]
        ext v
        rfl
      have h2 :
          (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex 2 ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ β.2 n
              (erratumWitnessP β).1) =
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 n
            erratumE01 := by
        rw [Finset.sum_eq_single erratumAlpha01]
        · rw [erratumWitnessP_apply_alpha01]
        · intro β hβ hne
          exact absurd (totalMultiIndex_two_rank_two_unique β (Finset.mem_filter.mp hβ).2) hne
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot
      rw [h1, h2, zero_add]
    · have hα01 : α = erratumAlpha01 := totalMultiIndex_two_rank_two_unique α hα
      subst hα01
      rw [erratumWitnessP_apply_alpha01]
      dsimp only
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hflow n]
  · rintro ⟨u, ⟨hu_int1, _⟩, hu_om, hu_junc⟩
    obtain ⟨hom0, _⟩ := (mem_singleFactorOpenDiracFiber_iff erratumI₂ erratumQ₂ erratumZ₀ 0 _).mp
      (hu_om 0)
    obtain ⟨_, hj01⟩ := (mem_higherRankJunctionDiracFiber_iff erratumI₂ erratumQ₂
      erratumAlpha01.2 _ _).mp (hu_junc erratumAlpha01 (by decide))
    have hu0 : rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0 (u (rankOneTotalIndex 0)).1 =
        subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0 erratumE01 := by
      have hL :
          canonicalFlat (erratumI₂ 0) (erratumQ₂ 0) (erratumZ₀ 0)
            ((rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ 0
              (erratumWitnessP (rankOneTotalIndex 0))).2) =
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
            erratumE01 := by
        have hs :
            (rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ 0
              (erratumWitnessP (rankOneTotalIndex 0))).2 =
            erratumFSingle 0 :=
          congrFun (erratumWitnessP_snd_rankOne 0) ⟨0, Nat.zero_lt_one⟩
        exact (congrArg (canonicalFlat (erratumI₂ 0) (erratumQ₂ 0) (erratumZ₀ 0)) hs).trans
          ((hinv 0).self_apply_inverse _)
      have hR :
          (rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ 0
              (erratumWitnessP (rankOneTotalIndex 0))).1 +
            (rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ 0 (u (rankOneTotalIndex 0))).1 =
          rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0 (u (rankOneTotalIndex 0)).1 := by
        have h1 :
            (rankOnePortEquiv erratumI₂ erratumQ₂ erratumZ₀ 0
              (erratumWitnessP (rankOneTotalIndex 0))).1 = 0 :=
          (congrArg (rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0)
            (erratumWitnessP_fst_rankOne 0)).trans erratum_rankOneCovectorEquiv_zero
        rw [h1, zero_add]
        rfl
      exact hR.symm.trans (hom0.symm.trans hL)
    have hu01 : (u erratumAlpha01).1 = -erratumE01 := by
      rw [erratumWitnessP_apply_alpha01] at hj01
      exact hj01
    have hint0 :=
      (hu_int1 0).trans
        ((sum_totalMultiIndex_split_rank_one
          (fun α : TotalMultiIndex 2 ↦
            subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ α.2 0 (u α).1)).trans
          (congrArg (· + _) (erratum_sum_rank_one_pullback u 0)))
    have hsum2 :
        (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex 2 ↦ 2 ≤ β.1.1),
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ β.2 0 (u β).1) =
        subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
          (u erratumAlpha01).1 := by
      rw [Finset.sum_eq_single erratumAlpha01]
      · intro β hβ hne
        exact absurd (totalMultiIndex_two_rank_two_unique β (Finset.mem_filter.mp hβ).2) hne
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot
    have hint0' := hint0.trans (congrArg _ hsum2)
    have hterm0 :
        rankOneCovectorEquiv erratumI₂ erratumQ₂ erratumZ₀ 0 (u (rankOneTotalIndex 0)).1 +
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
            (u erratumAlpha01).1 =
        subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0 erratumE01 +
          subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
            (-erratumE01) :=
      congrArg₂ (· + ·) hu0
        (congrArg (subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0) hu01)
    have hint0'' := (congrArg Neg.neg hu0).symm.trans (hint0'.trans hterm0)
    have heval := DFunLike.congr_fun hint0'' erratumF0
    simp only [neg_apply, add_apply] at heval
    have hneg_val :
        (subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
          (-erratumE01)) erratumF0 =
        -(subFactorCovectorPullback erratumI₂ erratumQ₂ erratumZ₀ erratumAlpha01.2 0
          erratumE01 erratumF0) :=
      rfl
    rw [hneg_val, erratumE01_subFactor_0] at heval
    norm_num at heval

end ErratumCounterexamples

end Papers.arxiv_2607_20740
