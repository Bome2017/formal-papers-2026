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

public import Papers.arxiv_2607_20740.SymplecticSplit

/-!
# High-Resolution Dirac Structure and Legendre-Analogue Transition Maps

This module formalizes the high-resolution Dirac structure `\mathscr{D}_N` and the
Legendre-analogue transition maps of Section 4.3 of Kaja Krhac and Frederic P. Schuller,
*High-resolution decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`,
`eqs. 750, 870–911`):

1. **High-resolution Dirac structure `\mathscr{D}_N` (`eqs. 870, 882`)**:
   - Fiber `highResDiracFiber` (`\mathscr{D}_{N, z}`), isotropy `highResDirac_isotropic`
     (`eq. 882` right), half-rank isomorphism `highResDiracEffortEquiv`
     (`finrank_highResDiracFiber_mul_two`, `eq. 882` left).
2. **Equivalence with low-resolution canonical Hamiltonian dynamics (`eq. 750`)**:
   - `mem_highResDiracFiber_iff_mem_lowResDiracFiber` and
     `isHamiltonianTrajectory_iff_highResDirac` (`eq. 902`).
3. **Legendre-analogue transition maps (`eq. 888`)**:
   - Four-step decomposition maps `legendreMu` (`\mu_n`) and `legendreSigma`
     (`\sigma_{i_1\dots i_r}`) and the identity `legendreSigma_comp_legendreMu`.

## Main declarations

- `Papers.«arxiv-2607.20740».highResDiracFiber`,
  `Papers.«arxiv-2607.20740».mem_highResDiracFiber_iff`,
  `Papers.«arxiv-2607.20740».highResDirac_flow_all`,
  `Papers.«arxiv-2607.20740».highResDirac_isotropic`,
  `Papers.«arxiv-2607.20740».highResDiracEffortEquiv`,
  `Papers.«arxiv-2607.20740».finrank_highResDiracFiber_mul_two`.
- `Papers.«arxiv-2607.20740».mem_highResDiracFiber_iff_mem_lowResDiracFiber`,
  `Papers.«arxiv-2607.20740».isHamiltonianTrajectory_iff_highResDirac`.
- `Papers.«arxiv-2607.20740».legendreMu`,
  `Papers.«arxiv-2607.20740».legendreSigma`,
  `Papers.«arxiv-2607.20740».legendreSigma_comp_legendreMu`.

## Source correspondence

- `main.tex`: Section 4.3 (`\label{lowhighequiv}`,
  `\label{hiresDleaner}`, `\label{musigmadef}`).
-/

@[expose] public section

noncomputable section

open Bundle Finset Manifold TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2607_20740

section HighResDirac

variable {N : ℕ} {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (Q : Fin N → Type*) [∀ n, TopologicalSpace (Q n)] [∀ n, ChartedSpace (H n) (Q n)]
  [∀ n, IsManifold (I n) ∞ (Q n)]

private lemma subFactorCovectorPullback_zero (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N) :
    subFactorCovectorPullback I Q z i n 0 = 0 := by
  ext v
  rfl

private lemma subFactorCovectorPullback_add (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N)
    (e₁ e₂ : TangentSpace (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i z) →L[ℝ] ℝ) :
    subFactorCovectorPullback I Q z i n (e₁ + e₂) =
      subFactorCovectorPullback I Q z i n e₁ + subFactorCovectorPullback I Q z i n e₂ := by
  ext v
  rfl

private lemma subFactorCovectorPullback_smul (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N) (c : ℝ)
    (e₁ : TangentSpace (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i z) →L[ℝ] ℝ) :
    subFactorCovectorPullback I Q z i n (c • e₁) =
      c • subFactorCovectorPullback I Q z i n e₁ := by
  ext v
  rfl

private lemma subFactorTangentPushforward_add (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (n : Fin N) (f₁ f₂ : TangentSpace (cotangentModel (I n)) (z n)) :
    subFactorTangentPushforward I Q z i n (f₁ + f₂) =
      subFactorTangentPushforward I Q z i n f₁ +
        subFactorTangentPushforward I Q z i n f₂ :=
  (mfderiv (cotangentModel (I n)) (subPhaseModel I i)
    (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
      pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)).map_add f₁ f₂

private lemma subFactorTangentPushforward_smul (z : SplitPhaseSpace I Q) {r : ℕ}
    (i : MultiIndex N r) (n : Fin N) (c : ℝ)
    (f₁ : TangentSpace (cotangentModel (I n)) (z n)) :
    subFactorTangentPushforward I Q z i n (c • f₁) =
      c • subFactorTangentPushforward I Q z i n f₁ :=
  (mfderiv (cotangentModel (I n)) (subPhaseModel I i)
    (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
      pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)).map_smul c f₁

private lemma highResPortFiber_fst_smul {r : ℕ} (i : MultiIndex N r)
    (v : SubPhaseSpace I Q i) (c : ℝ) (x : HighResPortFiber I Q i v) :
    (c • x).1 = c • x.1 :=
  rfl

private lemma highResPortFiber_snd_smul {r : ℕ} (i : MultiIndex N r)
    (v : SubPhaseSpace I Q i) (c : ℝ) (x : HighResPortFiber I Q i v) :
    (c • x).2 = c • x.2 :=
  rfl

/-- Defining predicate for membership in `highResDiracFiber I Q z`. -/
def highResDiracPred (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) : Prop :=
  (∀ n : Fin N,
    canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q p n) =
      ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1) ∧
  (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
    (p α).2 = ∑ n : Fin N,
      subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n))

/-- The zero port element satisfies `highResDiracPred`. -/
theorem highResDirac_zero_mem (z : SplitPhaseSpace I Q) :
    highResDiracPred I Q z 0 := by
  let p0 : TotalHighResPortFiber I Q z := fun _ ↦ (0, 0)
  change (∀ n : Fin N,
    canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q p0 n) =
      ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n 0) ∧
    (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
      (0 : TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) α.2 z)) =
        ∑ n : Fin N,
          subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p0 n))
  refine ⟨fun n ↦ ?_, fun α _ ↦ ?_⟩
  · have hflow0 : singleFactorFlow I Q p0 n = 0 := rfl
    calc
      canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q p0 n) =
          canonicalFlat (I n) (Q n) (z n) 0 :=
        congrArg (canonicalFlat (I n) (Q n) (z n)) hflow0
      _ = 0 := (canonicalFlat (I n) (Q n) (z n)).map_zero
      _ = ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n 0 :=
        (Finset.sum_eq_zero fun α _ ↦ subFactorCovectorPullback_zero I Q z α.2 n).symm
  · have hflow0 : ∀ n : Fin N, singleFactorFlow I Q p0 n = 0 := fun _ ↦ rfl
    refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
    calc
      subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p0 n) =
          subFactorTangentPushforward I Q z α.2 n 0 :=
        congrArg (subFactorTangentPushforward I Q z α.2 n) (hflow0 n)
      _ = 0 :=
        (mfderiv (cotangentModel (I n)) (subPhaseModel I α.2)
          (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) α.2 ∘
            pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)).map_zero

/-- Closure of `highResDiracPred` under addition. -/
theorem highResDirac_add_mem (z : SplitPhaseSpace I Q)
    {p q : TotalHighResPortFiber I Q z}
    (hp : highResDiracPred I Q z p) (hq : highResDiracPred I Q z q) :
    highResDiracPred I Q z (p + q) := by
  refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
  · rw [singleFactorFlow_add, map_add, hp.1 n, hq.1 n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change subFactorCovectorPullback I Q z α.2 n (p α).1 +
        subFactorCovectorPullback I Q z α.2 n (q α).1 =
      subFactorCovectorPullback I Q z α.2 n ((p α).1 + (q α).1)
    rw [subFactorCovectorPullback_add]
  · change (p α).2 + (q α).2 = _
    rw [hp.2 α hα, hq.2 α hα, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [singleFactorFlow_add, subFactorTangentPushforward_add]

/-- Closure of `highResDiracPred` under scalar multiplication. -/
theorem highResDirac_smul_mem (z : SplitPhaseSpace I Q)
    (c : ℝ) {p : TotalHighResPortFiber I Q z}
    (hp : highResDiracPred I Q z p) :
    highResDiracPred I Q z (c • p) := by
  refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
  · calc
      canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q (c • p) n) =
          canonicalFlat (I n) (Q n) (z n) (c • singleFactorFlow I Q p n) :=
        congrArg (canonicalFlat (I n) (Q n) (z n)) (singleFactorFlow_smul I Q c p n)
      _ = c • canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q p n) :=
        (canonicalFlat (I n) (Q n) (z n)).map_smul c (singleFactorFlow I Q p n)
      _ = c • ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1 :=
        congrArg (c • ·) (hp.1 n)
      _ = ∑ α : TotalMultiIndex N, c • subFactorCovectorPullback I Q z α.2 n (p α).1 :=
        Finset.smul_sum
      _ = ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n ((c • p) α).1 :=
        Finset.sum_congr rfl fun α _ ↦ subFactorCovectorPullback_smul I Q z α.2 n c (p α).1
  · have hsmul2 : ((c • p) α).2 = c • (p α).2 := rfl
    calc
      ((c • p) α).2 = c • (p α).2 := hsmul2
      _ = c • ∑ n : Fin N,
          subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) :=
        congrArg (c • ·) (hp.2 α hα)
      _ = ∑ n : Fin N,
          c • subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) :=
        Finset.smul_sum
      _ = ∑ n : Fin N,
          subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q (c • p) n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        calc
          c • subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) =
              subFactorTangentPushforward I Q z α.2 n (c • singleFactorFlow I Q p n) :=
            (subFactorTangentPushforward_smul I Q z α.2 n c (singleFactorFlow I Q p n)).symm
          _ = subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q (c • p) n) :=
            congrArg (subFactorTangentPushforward I Q z α.2 n)
              (singleFactorFlow_smul I Q c p n).symm

/-- **High-resolution Dirac structure `\mathscr{D}_N` (`eq. 870`)**:
over `z \in T^*Q_1 \times \dots \times T^*Q_N`, `\mathscr{D}_{N, z}` consists of all families
`((e_\alpha, f_\alpha))_{\alpha \in \mathcal{I}} \in \bigsolder^{\mathrm{lex}} P_{i_1\dots i_r}`
such that:
1. `\omega_{n\flat}(f_{\{n\}}) = \sum_{\alpha \in \mathcal{I}}`
   `(s^{T^*Q}_{\alpha} \circ m^{T^*Q}_n(\overline{z}))^* e_\alpha`
   for every `n \in \{1, \dots, N\}`, and
2. `f_\alpha = \sum_{n=1}^N (s^{T^*Q}_{\alpha} \circ m^{T^*Q}_n(\overline{z}))_* f_{\{n\}}`
   for every `\alpha \in \mathcal{I}` with `|\alpha| \ge 2`. -/
def highResDiracFiber (z : SplitPhaseSpace I Q) :
    Submodule ℝ (TotalHighResPortFiber I Q z) where
  carrier := { p | highResDiracPred I Q z p }
  zero_mem' := highResDirac_zero_mem I Q z
  add_mem' := highResDirac_add_mem I Q z
  smul_mem' := highResDirac_smul_mem I Q z

/-- Membership criterion for `highResDiracFiber`. -/
@[simp]
theorem mem_highResDiracFiber_iff (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) :
    p ∈ highResDiracFiber I Q z ↔
      (∀ n : Fin N,
        canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q p n) =
          ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1) ∧
      (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
        (p α).2 = ∑ n : Fin N,
          subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n)) := by
  rfl

/-- The flow consistency condition
`f_\alpha = \sum_{n=1}^N (s^{T^*Q}_\alpha \circ m^{T^*Q}_n(\overline{z}))_* f_{\{n\}}`
holds for **all** `\alpha \in \mathcal{I}` (automatically for `|\alpha| = 1` as well). -/
theorem highResDirac_flow_all (z : SplitPhaseSpace I Q)
    {p : TotalHighResPortFiber I Q z} (hp : p ∈ highResDiracFiber I Q z)
    (α : TotalMultiIndex N) :
    (p α).2 = ∑ n : Fin N,
      subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) := by
  rcases α with ⟨⟨r, hr1, hrN⟩, i⟩
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · let n₀ : Fin N := i.1 0
    have hi : i = rankOneMultiIndex n₀ := by
      ext a
      obtain rfl : a = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim a ⟨0, Nat.zero_lt_one⟩
      rfl
    rw [hi]
    change (p (rankOneTotalIndex n₀)).2 =
      ∑ n : Fin N, subFactorTangentPushforward I Q z (rankOneMultiIndex n₀) n
        (singleFactorFlow I Q p n)
    rw [sum_subFactorTangentPushforward_singleton I Q z n₀ (singleFactorFlow I Q p)]
    funext a
    obtain rfl : a = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt))
    rw [singleFactorFlow_def]
    rfl
  · have hr2 : 2 ≤ r := by omega
    exact ((mem_highResDiracFiber_iff I Q z p).mp hp).2 ⟨⟨r, hr1, hrN⟩, i⟩ hr2

/-- **Isotropy (power balance) of `\mathscr{D}_N` (`eq. 882` right)**:
`\sum_{i \in \mathcal{I}} e_{i_1\dots i_r}(f_{i_1\dots i_r}) = 0` for every
`\bigolist (e_{i_1\dots i_r}, f_{i_1\dots i_r}) \in \mathscr{D}_{N, z}`. -/
theorem highResDirac_isotropic (z : SplitPhaseSpace I Q)
    {p : TotalHighResPortFiber I Q z} (hp : p ∈ highResDiracFiber I Q z) :
    (∑ α : TotalMultiIndex N, (p α).1 (p α).2) = 0 := by
  have h1 : (∑ α : TotalMultiIndex N, (p α).1 (p α).2) =
      ∑ α : TotalMultiIndex N, ∑ n : Fin N,
        subFactorCovectorPullback I Q z α.2 n (p α).1 (singleFactorFlow I Q p n) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [highResDirac_flow_all I Q z hp α, map_sum]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hsum_cov :
      (∑ α : TotalMultiIndex N,
        subFactorCovectorPullback I Q z α.2 n (p α).1 (singleFactorFlow I Q p n)) =
      (∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1)
        (singleFactorFlow I Q p n) :=
    (sum_apply _ _ _).symm
  rw [hsum_cov, ← ((mem_highResDiracFiber_iff I Q z p).mp hp).1 n,
    canonicalFlat_def, SmoothTwoForm.flat_apply, ← SmoothForm.bilinFormAt_apply]
  exact SmoothForm.isAlt_bilinFormAt (canonicalSymplecticForm (I n) (Q n)) (z n) _

/-- **Half-rank isomorphism for `\mathscr{D}_N` (`eq. 882` left)**: in finite dimensions, the
effort projection `p \mapsto (p_\alpha.1)_{\alpha \in \mathcal{I}}` identifies `\mathscr{D}_{N, z}`
linearly with
`\prod_{\alpha \in \mathcal{I}} T^*_{s_\alpha(z)}(T^*Q_{i_1}\times\dots\times T^*Q_{i_r})`. -/
def highResDiracEffortEquiv [∀ n, FiniteDimensional ℝ (E n)] (z : SplitPhaseSpace I Q) :
    highResDiracFiber I Q z ≃ₗ[ℝ]
      (∀ α : TotalMultiIndex N,
        TangentSpace (subPhaseModel I α.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z) →L[ℝ] ℝ) :=
  have hinv : ∀ n : Fin N,
      (canonicalFlat (I n) (Q n) (z n)).IsInvertible :=
    fun n ↦ (CotangentBundle.isSymplectic_symplecticForm
      (I := I n) (M := Q n)).isNondegenerate.isInvertible_flat (z n)
  let fSingle (e : ∀ α : TotalMultiIndex N,
      TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z) →L[ℝ] ℝ) (n : Fin N) :
      TangentSpace (cotangentModel (I n)) (z n) :=
    (canonicalFlat (I n) (Q n) (z n)).inverse
      (∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (e α))
  let invPt (e : ∀ α : TotalMultiIndex N,
      TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z) →L[ℝ] ℝ) :
      TotalHighResPortFiber I Q z :=
    fun α ↦ (e α, ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (fSingle e n))
  { toFun := fun p α ↦ (p.1 α).1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun e ↦
      ⟨invPt e,
       by
         have hsingle_eq : ∀ m : Fin N,
             (∑ n : Fin N,
               subFactorTangentPushforward I Q z (rankOneMultiIndex m) n (fSingle e n)) 0 =
               fSingle e m := fun m ↦
           congrFun (sum_subFactorTangentPushforward_singleton I Q z m (fSingle e)) 0
         have hflow_m : ∀ m : Fin N, singleFactorFlow I Q (invPt e) m = fSingle e m :=
           fun m ↦ hsingle_eq m
         refine ⟨fun m ↦ ?_, fun α _ ↦ ?_⟩
         · rw [hflow_m m]
           exact (hinv m).self_apply_inverse _
         · dsimp only [invPt]
           refine Finset.sum_congr rfl fun m _ ↦ ?_
           rw [hflow_m m]⟩
    left_inv := fun ⟨p, hp⟩ ↦ by
      apply Subtype.ext
      funext α
      refine Prod.ext rfl ?_
      dsimp only [invPt]
      have hsingle_id : ∀ n : Fin N,
          fSingle (fun β ↦ (p β).1) n = singleFactorFlow I Q p n := by
        intro n
        dsimp only [fSingle]
        rw [← ((mem_highResDiracFiber_iff I Q z p).mp hp).1 n]
        exact (hinv n).inverse_apply_self _
      rw [highResDirac_flow_all I Q z hp α]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hsingle_id n]
    right_inv := fun _ ↦ rfl }

/-- **Half-rank dimension formula for `\mathscr{D}_N` (`eq. 882`)**:
`\dim \mathscr{D}_{N, z} \cdot 2 = \dim P_{N, z}`. -/
theorem finrank_highResDiracFiber_mul_two [∀ n, FiniteDimensional ℝ (E n)]
    (z : SplitPhaseSpace I Q) :
    Module.finrank ℝ (highResDiracFiber I Q z) * 2 =
      Module.finrank ℝ (TotalHighResPortFiber I Q z) := by
  have : ∀ α : TotalMultiIndex N,
      Module.Finite ℝ (HighResPortFiber I Q α.2
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z)) :=
    fun _ ↦ Module.Finite.prod
  rw [(highResDiracEffortEquiv I Q z).finrank_eq, Module.finrank_pi_fintype]
  change (∑ α : TotalMultiIndex N,
      Module.finrank ℝ (TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z) →L[ℝ] ℝ)) * 2 =
    Module.finrank ℝ (∀ α : TotalMultiIndex N,
      HighResPortFiber I Q α.2 (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z))
  rw [Module.finrank_pi_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : Module.finrank ℝ (HighResPortFiber I Q α.2
      (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z)) =
      Module.finrank ℝ (TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z) →L[ℝ] ℝ) +
      Module.finrank ℝ (TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z)) :=
    Module.finrank_prod
  rw [hprod]
  have hdual : Module.finrank ℝ (TangentSpace (subPhaseModel I α.2)
      (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z) →L[ℝ] ℝ) =
      Module.finrank ℝ (TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z)) := by
    rw [LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z)) (F' := ℝ)).symm,
      Subspace.dual_finrank_eq]
  omega

private def mergeFactorTangent
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q)) (n : Fin N)
    (An : TangentSpace (cotangentModel (I n)) (cotangentBundleSplit I Q w n)) :
    TangentSpace (cotangentModel (totalConfigModel I)) w :=
  mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
    (cotangentBundleMerge I Q) (cotangentBundleSplit I Q w)
    (tangentPiSingle (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) (cotangentBundleSplit I Q w) n An)

private lemma subFactorTangentPushforward_eq_pointSplit_tangentPiSingle
    (z : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r) (n : Fin N)
    (An : TangentSpace (cotangentModel (I n)) (z n)) :
    subFactorTangentPushforward I Q z i n An =
      mfderiv (splitPhaseModel I) (subPhaseModel I i)
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i) z
        (tangentPiSingle (fun m ↦ cotangentModel (I m))
          (fun m ↦ CotangentBundle (I m) (Q m)) z n An) := by
  have hs_diff : MDifferentiableAt (splitPhaseModel I) (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i) z :=
    (contMDiff_pointSplit (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) i (k := ∞)).mdifferentiable (by simp) z
  have hm_diff : MDifferentiableAt (cotangentModel (I n)) (splitPhaseModel I)
      (pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n) :=
    (contMDiff_pointMerge (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) n z (k := ∞)).mdifferentiable (by simp) (z n)
  have hs_at_merge : MDifferentiableAt (splitPhaseModel I) (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i)
      (pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z (z n)) := by
    rw [pointMerge_self]
    exact hs_diff
  have hsingle :
      mfderiv (cotangentModel (I n)) (splitPhaseModel I)
        (pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n) An =
      tangentPiSingle (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) z n An :=
    DFunLike.congr_fun
      (mfderiv_pointMerge (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) n z (z n)) An
  rw [subFactorTangentPushforward_def, mfderiv_comp_apply (z n) hs_at_merge hm_diff An,
    hsingle, pointMerge_self]

private lemma mfderiv_cotangentBundleSplit_comp_merge
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (v0 : TangentSpace (splitPhaseModel I) (cotangentBundleSplit I Q w)) :
    mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w
      (mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
        (cotangentBundleMerge I Q) (cotangentBundleSplit I Q w) v0) = v0 := by
  let z := cotangentBundleSplit I Q w
  have hS_merge_diff : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) (cotangentBundleMerge I Q z) :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) (cotangentBundleMerge I Q z)
  have hM_diff : MDifferentiableAt (splitPhaseModel I) (cotangentModel (totalConfigModel I))
      (cotangentBundleMerge I Q) z :=
    (contMDiff_cotangentBundleMerge I Q).mdifferentiable (by simp) z
  have hcomp : cotangentBundleSplit I Q ∘ cotangentBundleMerge I Q = id :=
    funext (cotangentBundleSplit_cotangentBundleMerge I Q)
  have h1 := mfderiv_comp_apply z hS_merge_diff hM_diff v0
  rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at h1
  have hMw : cotangentBundleMerge I Q z = w := cotangentBundleMerge_cotangentBundleSplit I Q w
  generalize cotangentBundleMerge I Q z = w' at hMw h1 ⊢
  cases hMw
  exact h1.symm

private theorem subFactorTangentPushforward_eq_comp_merge
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (n : Fin N) {r : ℕ} (i : MultiIndex N r)
    (An : TangentSpace (cotangentModel (I n)) (cotangentBundleSplit I Q w n)) :
    subFactorTangentPushforward I Q (cotangentBundleSplit I Q w) i n An =
      mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I i)
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘ cotangentBundleSplit I Q) w
        (mergeFactorTangent I Q w n An) := by
  have hs_diff : MDifferentiableAt (splitPhaseModel I) (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i) (cotangentBundleSplit I Q w) :=
    (contMDiff_pointSplit (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) i (k := ∞)).mdifferentiable (by simp)
      (cotangentBundleSplit I Q w)
  have hS_diff : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) w
  rw [subFactorTangentPushforward_eq_pointSplit_tangentPiSingle I Q
      (cotangentBundleSplit I Q w) i n An,
    mfderiv_comp_apply w hs_diff hS_diff (mergeFactorTangent I Q w n An),
    mergeFactorTangent, mfderiv_cotangentBundleSplit_comp_merge]

private theorem canonicalFlat_singleton_eq_comp_merge
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (f : TangentSpace (cotangentModel (totalConfigModel I)) w)
    (n : Fin N)
    (An : TangentSpace (cotangentModel (I n)) (cotangentBundleSplit I Q w n)) :
    canonicalFlat (I n) (Q n) (cotangentBundleSplit I Q w n)
      ((mfderiv (cotangentModel (totalConfigModel I))
        (subPhaseModel I (rankOneMultiIndex n))
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) ∘
          cotangentBundleSplit I Q) w f) 0) An =
      canonicalFlat (totalConfigModel I) (TotalConfig Q) w f
        (mergeFactorTangent I Q w n An) := by
  have hpi_rankOne : ∀ (z' : SplitPhaseSpace I Q) (m : Fin N)
      (v : TangentSpace (splitPhaseModel I) z'),
      (mfderiv (splitPhaseModel I) (subPhaseModel I (rankOneMultiIndex m))
        (pointSplit (fun k ↦ CotangentBundle (I k) (Q k)) (rankOneMultiIndex m)) z' v) 0 =
        tangentPiProj (fun k ↦ cotangentModel (I k))
          (fun k ↦ CotangentBundle (I k) (Q k)) v m := by
    intro z' m v
    have hpi : mfderiv (splitPhaseModel I) (subPhaseModel I (rankOneMultiIndex m))
        (pointSplit (fun k ↦ CotangentBundle (I k) (Q k)) (rankOneMultiIndex m)) z' =
        ContinuousLinearMap.pi (fun _ : Fin 1 ↦
          mfderiv (splitPhaseModel I) (cotangentModel (I m))
            (pointSplitSingle (fun k ↦ CotangentBundle (I k) (Q k)) m) z') :=
      TauCeti.mfderiv_pi fun _ ↦
        (contMDiff_pointSplitSingle (fun k ↦ cotangentModel (I k))
          (fun k ↦ CotangentBundle (I k) (Q k)) m (k := ∞)).mdifferentiable (by simp) z'
    rw [hpi]
    simp only [mfderiv_pointSplitSingle, tangentPiProj_apply]
    rfl
  let z := cotangentBundleSplit I Q w
  have hS_diff : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) w
  have hs_diff : ∀ m : Fin N, MDifferentiableAt (splitPhaseModel I)
      (subPhaseModel I (rankOneMultiIndex m))
      (pointSplit (fun k ↦ CotangentBundle (I k) (Q k)) (rankOneMultiIndex m)) z :=
    fun m ↦ (contMDiff_pointSplit (fun k ↦ cotangentModel (I k))
      (fun k ↦ CotangentBundle (I k) (Q k)) (rankOneMultiIndex m) (k := ∞)).mdifferentiable
      (by simp) z
  have hM_diff : MDifferentiableAt (splitPhaseModel I) (cotangentModel (totalConfigModel I))
      (cotangentBundleMerge I Q) z :=
    (contMDiff_cotangentBundleMerge I Q).mdifferentiable (by simp) z
  let fn : ∀ m : Fin N, TangentSpace (cotangentModel (I m)) (z m) :=
    fun m ↦ (mfderiv (cotangentModel (totalConfigModel I))
      (subPhaseModel I (rankOneMultiIndex m))
      (pointSplit (fun k ↦ CotangentBundle (I k) (Q k)) (rankOneMultiIndex m) ∘
        cotangentBundleSplit I Q) w f) 0
  have hSf_split :
      mergeTangentPushforward (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) z fn =
      mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
        (cotangentBundleSplit I Q) w f := by
    have h1 := mergeTangentPushforward_splitTangentPushforward
      (fun m ↦ cotangentModel (I m)) (fun m ↦ CotangentBundle (I m) (Q m)) z
      (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
        (cotangentBundleSplit I Q) w f)
    rw [← h1]
    congr 1
    funext m
    dsimp only [fn]
    rw [splitTangentPushforward_apply, mfderiv_comp_apply w (hs_diff m) hS_diff]
    exact hpi_rankOne z m _
  let singleAn : ∀ m : Fin N, TangentSpace (cotangentModel (I m)) (z m) :=
    Pi.single (M := fun m ↦ TangentSpace (cotangentModel (I m)) (z m)) n An
  have hmerge_single :
      mergeTangentPushforward (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) z singleAn =
      tangentPiSingle (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) z n An := by
    rw [mergeTangentPushforward_apply, Finset.sum_eq_single n]
    · dsimp only [singleAn]
      rw [Pi.single_eq_same]
    · intro m _ hmn
      dsimp only [singleAn]
      rw [Pi.single_eq_of_ne hmn, tangentPiSingle_apply]
      exact (ContinuousLinearMap.pi (Pi.single (M := fun i : Fin N ↦
        E m × (E m →L[ℝ] ℝ) →L[ℝ] E i × (E i →L[ℝ] ℝ)) m
        (ContinuousLinearMap.id ℝ (E m × (E m →L[ℝ] ℝ))))).map_zero
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  have hsc := canonicalSymplecticForm_merge_eq_sum I Q z fn singleAn
  rw [hSf_split, hmerge_single] at hsc
  have hrhs : (∑ m : Fin N,
      (canonicalSymplecticForm (I m) (Q m)).bilinFormAt (z m) (fn m) (singleAn m)) =
      (canonicalSymplecticForm (I n) (Q n)).bilinFormAt (z n) (fn n) An := by
    rw [Finset.sum_eq_single n]
    · dsimp only [singleAn]
      rw [Pi.single_eq_same]
    · intro m _ hmn
      dsimp only [singleAn]
      rw [Pi.single_eq_of_ne hmn,
        ((canonicalSymplecticForm (I m) (Q m)).bilinFormAt (z m) (fn m)).map_zero]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  rw [hrhs] at hsc
  have hcomp : cotangentBundleMerge I Q ∘ cotangentBundleSplit I Q = id :=
    funext (cotangentBundleMerge_cotangentBundleSplit I Q)
  have hMS_f := mfderiv_comp_apply w hM_diff hS_diff f
  rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at hMS_f
  have hflatL :
      canonicalFlat (I n) (Q n) (cotangentBundleSplit I Q w n)
        ((mfderiv (cotangentModel (totalConfigModel I))
          (subPhaseModel I (rankOneMultiIndex n))
          (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) ∘
            cotangentBundleSplit I Q) w f) 0) An =
      (canonicalSymplecticForm (I n) (Q n)).bilinFormAt (cotangentBundleSplit I Q w n)
        ((mfderiv (cotangentModel (totalConfigModel I))
          (subPhaseModel I (rankOneMultiIndex n))
          (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) ∘
            cotangentBundleSplit I Q) w f) 0) An := by
    rw [canonicalFlat_def]
    exact (SmoothTwoForm.flat_apply _ _ _ _).trans (SmoothForm.bilinFormAt_apply _ _ _ _).symm
  have hflatR :
      canonicalFlat (totalConfigModel I) (TotalConfig Q) w f
        (mergeFactorTangent I Q w n An) =
      (canonicalSymplecticForm (totalConfigModel I) (TotalConfig Q)).bilinFormAt w f
        (mergeFactorTangent I Q w n An) := by
    rw [canonicalFlat_def]
    exact (SmoothTwoForm.flat_apply _ _ _ _).trans (SmoothForm.bilinFormAt_apply _ _ _ _).symm
  rw [hflatL, hflatR]
  have hMw : cotangentBundleMerge I Q z = w := cotangentBundleMerge_cotangentBundleSplit I Q w
  change (canonicalSymplecticForm (I n) (Q n)).bilinFormAt (z n) (fn n) An =
    (canonicalSymplecticForm (totalConfigModel I) (TotalConfig Q)).bilinFormAt w f
      (mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
        (cotangentBundleMerge I Q) z
        (tangentPiSingle (fun m ↦ cotangentModel (I m))
          (fun m ↦ CotangentBundle (I m) (Q m)) z n An))
  rw [← hsc]
  set v0 := tangentPiSingle (fun m ↦ cotangentModel (I m))
    (fun m ↦ CotangentBundle (I m) (Q m)) z n An
  generalize cotangentBundleMerge I Q z = w' at hMw hMS_f ⊢
  cases hMw
  rw [← hMS_f]

private theorem pushedForwardFlow_eq_sum_singleFactor
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (f : TangentSpace (cotangentModel (totalConfigModel I)) w)
    {r : ℕ} (i : MultiIndex N r) :
    mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I i)
      (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i ∘ cotangentBundleSplit I Q) w f =
    ∑ n : Fin N, subFactorTangentPushforward I Q (cotangentBundleSplit I Q w) i n
      ((mfderiv (cotangentModel (totalConfigModel I))
        (subPhaseModel I (rankOneMultiIndex n))
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) ∘
          cotangentBundleSplit I Q) w f) 0) := by
  have : IsManifold (splitPhaseModel I) ∞ (SplitPhaseSpace I Q) := TauCeti.instIsManifoldPi
  let z := cotangentBundleSplit I Q w
  have hS_diff : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) w
  have hs_diff : ∀ {s : ℕ} (j : MultiIndex N s),
      MDifferentiableAt (splitPhaseModel I) (subPhaseModel I j)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) j) z :=
    fun j ↦ (contMDiff_pointSplit (fun n ↦ cotangentModel (I n))
      (fun n ↦ CotangentBundle (I n) (Q n)) j (k := ∞)).mdifferentiable (by simp) z
  rw [mfderiv_comp w (hs_diff i) hS_diff]
  change (mfderiv (splitPhaseModel I) (subPhaseModel I i)
      (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i) z)
    (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w f) = _
  have h1 := mergeTangentPushforward_splitTangentPushforward
    (fun n ↦ cotangentModel (I n)) (fun n ↦ CotangentBundle (I n) (Q n)) z
    (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w f)
  rw [← h1, mergeTangentPushforward_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← subFactorTangentPushforward_eq_pointSplit_tangentPiSingle]
  congr 2
  have hpi : mfderiv (splitPhaseModel I) (subPhaseModel I (rankOneMultiIndex n))
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n)) z =
      ContinuousLinearMap.pi (fun _ : Fin 1 ↦
        mfderiv (splitPhaseModel I) (cotangentModel (I n))
          (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n) z) :=
    TauCeti.mfderiv_pi fun _ ↦
      (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) n (k := ∞)).mdifferentiable (by simp) z
  rw [mfderiv_comp_apply w (hs_diff (rankOneMultiIndex n)) hS_diff, hpi]
  simp only [splitTangentPushforward_apply, tangentPiProj_apply, mfderiv_pointSplitSingle]
  rfl

private lemma highResDirac_lowResDirac_pair_eq
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (e : TangentSpace (cotangentModel (totalConfigModel I)) w →L[ℝ] ℝ)
    (f : TangentSpace (cotangentModel (totalConfigModel I)) w)
    (eSub : ∀ α : TotalMultiIndex N,
      TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
          (cotangentBundleSplit I Q w)) →L[ℝ] ℝ)
    (he : e = ∑ α : TotalMultiIndex N,
      (eSub α) ∘L mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) w)
    (n : Fin N)
    (An : TangentSpace (cotangentModel (I n)) (cotangentBundleSplit I Q w n)) :
    (canonicalFlat (I n) (Q n) (cotangentBundleSplit I Q w n)
      ((mfderiv (cotangentModel (totalConfigModel I))
        (subPhaseModel I (rankOneMultiIndex n))
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) ∘
          cotangentBundleSplit I Q) w f) 0) -
      ∑ α : TotalMultiIndex N,
        subFactorCovectorPullback I Q (cotangentBundleSplit I Q w) α.2 n (eSub α)) An =
    (canonicalFlat (totalConfigModel I) (TotalConfig Q) w f - e)
      (mergeFactorTangent I Q w n An) := by
  rw [sub_apply, sub_apply, sum_apply,
    canonicalFlat_singleton_eq_comp_merge I Q w f n An]
  congr 1
  rw [he, sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [subFactorCovectorPullback_apply, ContinuousLinearMap.comp_apply]
  exact congrArg (eSub α) (subFactorTangentPushforward_eq_comp_merge I Q w n α.2 An)

private lemma mem_highResDiracFiber_imp_lowResDiracFiber
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (e : TangentSpace (cotangentModel (totalConfigModel I)) w →L[ℝ] ℝ)
    (f : TangentSpace (cotangentModel (totalConfigModel I)) w)
    (eSub : ∀ α : TotalMultiIndex N,
      TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
          (cotangentBundleSplit I Q w)) →L[ℝ] ℝ)
    (he : e = ∑ α : TotalMultiIndex N,
      (eSub α) ∘L mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) w)
    (hmem : (fun α : TotalMultiIndex N ↦
        (eSub α, mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) w f)) ∈
      highResDiracFiber I Q (cotangentBundleSplit I Q w)) :
    (e, f) ∈ lowResDiracFiber (totalConfigModel I) (TotalConfig Q) w := by
  have : IsManifold (splitPhaseModel I) ∞ (SplitPhaseSpace I Q) := TauCeti.instIsManifoldPi
  let z := cotangentBundleSplit I Q w
  have hS_diff : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) w
  have hM_diff : MDifferentiableAt (splitPhaseModel I) (cotangentModel (totalConfigModel I))
      (cotangentBundleMerge I Q) z :=
    (contMDiff_cotangentBundleMerge I Q).mdifferentiable (by simp) z
  have h1 := ((mem_highResDiracFiber_iff I Q z _).mp hmem).1
  rw [mem_lowResDiracFiber_iff, ← sub_eq_zero]
  ext v
  rw [zero_apply]
  have hcomp : cotangentBundleMerge I Q ∘ cotangentBundleSplit I Q = id :=
    funext (cotangentBundleMerge_cotangentBundleSplit I Q)
  have hMS_v :
      mfderiv (splitPhaseModel I) (cotangentModel (totalConfigModel I))
        (cotangentBundleMerge I Q) z
        (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
          (cotangentBundleSplit I Q) w v) = v := by
    have h1' := mfderiv_comp_apply w hM_diff hS_diff v
    rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at h1'
    exact h1'.symm
  let A := splitTangentPushforward (fun n ↦ cotangentModel (I n))
    (fun n ↦ CotangentBundle (I n) (Q n)) z
    (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) w v)
  have hv_sum : v = ∑ n : Fin N, mergeFactorTangent I Q w n (A n) := by
    have hA := mergeTangentPushforward_splitTangentPushforward
      (fun n ↦ cotangentModel (I n)) (fun n ↦ CotangentBundle (I n) (Q n)) z
      (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
        (cotangentBundleSplit I Q) w v)
    rw [← hA, mergeTangentPushforward_apply, map_sum] at hMS_v
    exact hMS_v.symm
  rw [hv_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have h1n :
      (canonicalFlat (I n) (Q n) (z n))
        ((mfderiv (cotangentModel (totalConfigModel I))
          (subPhaseModel I (rankOneMultiIndex n))
          (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) ∘
            cotangentBundleSplit I Q) w f) 0) =
      ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (eSub α) :=
    h1 n
  rw [← highResDirac_lowResDirac_pair_eq I Q w e f eSub he n (A n), h1n, sub_self, zero_apply]

private lemma lowResDiracFiber_imp_mem_highResDiracFiber
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (e : TangentSpace (cotangentModel (totalConfigModel I)) w →L[ℝ] ℝ)
    (f : TangentSpace (cotangentModel (totalConfigModel I)) w)
    (eSub : ∀ α : TotalMultiIndex N,
      TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
          (cotangentBundleSplit I Q w)) →L[ℝ] ℝ)
    (he : e = ∑ α : TotalMultiIndex N,
      (eSub α) ∘L mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) w)
    (hlow : (e, f) ∈ lowResDiracFiber (totalConfigModel I) (TotalConfig Q) w) :
    (fun α : TotalMultiIndex N ↦
        (eSub α, mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) w f)) ∈
      highResDiracFiber I Q (cotangentBundleSplit I Q w) := by
  have hlow' := (mem_lowResDiracFiber_iff (totalConfigModel I) (TotalConfig Q) w _).mp hlow
  rw [← sub_eq_zero] at hlow'
  refine (mem_highResDiracFiber_iff I Q (cotangentBundleSplit I Q w) _).mpr
    ⟨fun n ↦ ?_, fun α _ ↦ pushedForwardFlow_eq_sum_singleFactor I Q w f α.2⟩
  rw [← sub_eq_zero]
  ext An
  exact (highResDirac_lowResDirac_pair_eq I Q w e f eSub he n An).trans
    (congrArg (fun φ ↦ φ (mergeFactorTangent I Q w n An)) hlow')

/-- **Equivalence of high-resolution and low-resolution Dirac structures (`eq. 750`)**:
given `z = S^{Q\times}(w)` and any family of high-resolution efforts
`(e_\alpha)_{\alpha \in \mathcal{I}}` whose pulled-back sum equals
`e \in T^*_w(T^*(Q_1\times\dots\times Q_N))`, the induced high-resolution port element
`((e_\alpha, (s^{T^*Q}_\alpha \circ S^{Q\times})_* f))_{\alpha \in \mathcal{I}}`
lies in `\mathscr{D}_{N, z}` if and only if `(e, f) \in \mathscr{D}_w`. -/
theorem mem_highResDiracFiber_iff_mem_lowResDiracFiber
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (e : TangentSpace (cotangentModel (totalConfigModel I)) w →L[ℝ] ℝ)
    (f : TangentSpace (cotangentModel (totalConfigModel I)) w)
    (eSub : ∀ α : TotalMultiIndex N,
      TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
          (cotangentBundleSplit I Q w)) →L[ℝ] ℝ)
    (he : e = ∑ α : TotalMultiIndex N,
      (eSub α) ∘L mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) w) :
    (fun α : TotalMultiIndex N ↦
        (eSub α, mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) w f)) ∈
      highResDiracFiber I Q (cotangentBundleSplit I Q w) ↔
      (e, f) ∈ lowResDiracFiber (totalConfigModel I) (TotalConfig Q) w :=
  ⟨mem_highResDiracFiber_imp_lowResDiracFiber I Q w e f eSub he,
   lowResDiracFiber_imp_mem_highResDiracFiber I Q w e f eSub he⟩

/-- **Main trajectory equivalence (`eq. 750`)**: a smooth curve
`x : \mathbb{R} \to T^*(Q_1 \times \dots \times Q_N)` is a canonical Hamiltonian trajectory of `H`
if and only if at every time `t : \mathbb{R}` the high-resolution energy-storage family
`((dH_\alpha)_{x_\alpha(t)}, \dot x_\alpha(t))_{\alpha \in \mathcal{I}}` lies in
`\mathscr{D}_{N, S^{Q\times}(x(t))}`. -/
theorem isHamiltonianTrajectory_iff_highResDirac (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    (hH0 : Ham (cotangentBundleMerge I Q z₀) = 0)
    {x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q)}
    (hdiff : ∀ (t : ℝ) (α : TotalMultiIndex N),
      MDifferentiableAt (subPhaseModel I α.2) 𝓘(ℝ)
        (highResEnergyFunction I Q z₀ Ham α.2) (highResCurve I Q x α.2 t))
    (hx : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ) (cotangentModel (totalConfigModel I)) x t) :
    IsHamiltonianTrajectory (totalConfigModel I) (TotalConfig Q) Ham x ↔
      ∀ t : ℝ,
        (fun α : TotalMultiIndex N ↦
          (mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
              (highResCurve I Q x α.2 t),
            subCurveVelocity I Q x α.2 t)) ∈
          highResDiracFiber I Q (cotangentBundleSplit I Q (x t)) := by
  rw [isHamiltonianTrajectory_iff]
  constructor
  · intro hHam t
    have hlow : (hamiltonianDiff (totalConfigModel I) (TotalConfig Q) Ham (x t),
        curveVelocity (totalConfigModel I) (TotalConfig Q) x t) ∈
        lowResDiracFiber (totalConfigModel I) (TotalConfig Q) (x t) :=
      hHam t
    have hmem := (mem_highResDiracFiber_iff_mem_lowResDiracFiber I Q (x t)
      (hamiltonianDiff (totalConfigModel I) (TotalConfig Q) Ham (x t))
      (curveVelocity (totalConfigModel I) (TotalConfig Q) x t)
      (fun α ↦ mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
        (highResCurve I Q x α.2 t))
      (hamiltonianDiff_eq_sum_pullback I Q z₀ Ham hH0 (x t) (hdiff t))).mpr hlow
    refine Eq.mp ?_ hmem
    congr 1
    funext α
    ext
    · rfl
    · exact (subCurveVelocity_eq_mfderiv I Q (hx t) α.2).symm
  · intro hHigh t
    have hmem :
        (fun α : TotalMultiIndex N ↦
          (mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
              (highResCurve I Q x α.2 t),
            mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
              (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q)
              (x t) (curveVelocity (totalConfigModel I) (TotalConfig Q) x t))) ∈
          highResDiracFiber I Q (cotangentBundleSplit I Q (x t)) := by
      refine Eq.mp ?_ (hHigh t)
      congr 1
      funext α
      ext
      · rfl
      · exact subCurveVelocity_eq_mfderiv I Q (hx t) α.2
    exact (mem_highResDiracFiber_iff_mem_lowResDiracFiber I Q (x t)
      (hamiltonianDiff (totalConfigModel I) (TotalConfig Q) Ham (x t))
      (curveVelocity (totalConfigModel I) (TotalConfig Q) x t)
      (fun α ↦ mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
        (highResCurve I Q x α.2 t))
      (hamiltonianDiff_eq_sum_pullback I Q z₀ Ham hH0 (x t) (hdiff t))).mp hmem

/-! ### Legendre-analogue transition maps (`eq. 888`) -/

/-- **Legendre-analogue immersion `\mu_n : T^*Q_n \to T^*(Q_1 \times \dots \times Q_N)`**
(`eq. 888` left triangle): `\mu_n := M^{Q\times} \circ m^{T^*Q}_n(\overline{z})`. -/
def legendreMu (z : SplitPhaseSpace I Q) (n : Fin N)
    (zn : CotangentBundle (I n) (Q n)) :
    CotangentBundle (totalConfigModel I) (TotalConfig Q) :=
  cotangentBundleMerge I Q (pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z zn)

/-- **Legendre-analogue projection**
`\sigma_{i_1\dots i_r} : T^*(Q_1 \times \dots \times Q_N) \to`
`T^*Q_{i_1}\times\dots\times T^*Q_{i_r}` (`eq. 888` right triangle):
`\sigma_{i_1\dots i_r} := s^{T^*Q}_{i_1\dots i_r} \circ S^{Q\times}`. -/
def legendreSigma {r : ℕ} (i : MultiIndex N r)
    (w : CotangentBundle (totalConfigModel I) (TotalConfig Q)) :
    SubPhaseSpace I Q i :=
  pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i (cotangentBundleSplit I Q w)

end HighResDirac

section LegendreIdentity

variable {N : ℕ} {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (Q : Fin N → Type*) [∀ n, TopologicalSpace (Q n)] [∀ n, ChartedSpace (H n) (Q n)]

/-- **Four-step decomposition identity (`eq. 888`)**:
`\sigma_{i_1\dots i_r} \circ \mu_n = s^{T^*Q}_{i_1\dots i_r} \circ m^{T^*Q}_n(\overline{z})`. -/
theorem legendreSigma_comp_legendreMu (z : SplitPhaseSpace I Q) (n : Fin N)
    {r : ℕ} (i : MultiIndex N r) :
    legendreSigma I Q i ∘ legendreMu I Q z n =
      pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
        pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z := by
  funext zn
  dsimp only [Function.comp_apply, legendreSigma, legendreMu]
  rw [cotangentBundleSplit_cotangentBundleMerge]

end LegendreIdentity

end Papers.arxiv_2607_20740
