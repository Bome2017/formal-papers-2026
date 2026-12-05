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

public import TauCeti.Geometry.Manifold.MFDeriv.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Translate
public import Papers.arxiv_2607_20740.MultiIndex

/-!
# Splitting and Merging Along Factorisations

This module formalizes Sections 3.1–3.3 of Kaja Krhac and Frederic P. Schuller, *High-resolution
decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`):

1. **Point splitting and merging maps** (Section 3.1): `pointSplit` (`s^U_{i_1\dots i_r}`),
   `pointSplitSingle` (`s^U_n`), and `pointMerge` (`m^U_j(\overline{c_j}) = \mathrm{update}\ c\ j`),
   together with their composition laws (`pointSplit_comp_pointMerge`,
   `pointSplitSingle_comp_pointMerge_self`, `pointSplitSingle_comp_pointMerge_of_ne`),
   Kronecker-delta push-forwards (`mfderiv_pointSplitSingle_comp_pointMerge_self`,
   `mfderiv_pointSplitSingle_comp_pointMerge_of_ne`), and mutually orthogonal projector identities
   (`mfderiv_pointMerge_comp_pointSplitSingle_apply`,
   `sum_mfderiv_pointMerge_comp_pointSplitSingle`,
   `sum_cotangentPullback_pointMerge_comp_pointSplitSingle`).
2. **Splitting and merging push-forwards and pull-backs** (Section 3.2):
   `splitTangentPushforward` (`S^U_\times`), `mergeTangentPushforward` (`M^U_\times`),
   `splitCotangentPullback` (`S^{U\times}`), `mergeCotangentPullback` (`M^{U\times}`), their
   mutual inverse theorems (`tangentSplitEquiv`, `cotangentSplitEquiv`), and the smooth cotangent
   bundle splitting/merging maps `cotangentBundleSplit` and `cotangentBundleMerge`
   (`cotangentBundleSplitEquiv`, `contMDiff_cotangentBundleSplit`,
   `contMDiff_cotangentBundleMerge`).
3. **Duality and `(0, p)`-tensor pull-backs** (Section 3.3): `splitCotangentPairing`,
   `splitCotangentPullback_apply_eq` (`(S^{U\times}\alpha)(A_1,\dots,A_N) =
   \alpha(M^U_\times(A_1,\dots,A_N))`), `mergeCotangentPullback_apply_eq`
   (`(M^{U\times}(\alpha_1,\dots,\alpha_N))(A) = (\alpha_1,\dots,\alpha_N)(S^U_\times A)`), and
   `splitCovariantTensorPullback` / `mergeCovariantTensorPullback` for `(0, p)`-tensors.

## Main declarations

- `Papers.«arxiv-2607.20740».pointSplit`, `Papers.«arxiv-2607.20740».pointSplitSingle`,
  `Papers.«arxiv-2607.20740».pointMerge`.
- `Papers.«arxiv-2607.20740».mfderiv_pointSplitSingle_comp_pointMerge_self`,
  `Papers.«arxiv-2607.20740».mfderiv_pointSplitSingle_comp_pointMerge_of_ne`,
  `Papers.«arxiv-2607.20740».sum_mfderiv_pointMerge_comp_pointSplitSingle`,
  `Papers.«arxiv-2607.20740».sum_cotangentPullback_pointMerge_comp_pointSplitSingle`.
- `Papers.«arxiv-2607.20740».splitTangentPushforward`,
  `Papers.«arxiv-2607.20740».mergeTangentPushforward`,
  `Papers.«arxiv-2607.20740».tangentSplitEquiv`.
- `Papers.«arxiv-2607.20740».splitCotangentPullback`,
  `Papers.«arxiv-2607.20740».mergeCotangentPullback`,
  `Papers.«arxiv-2607.20740».cotangentSplitEquiv`,
  `Papers.«arxiv-2607.20740».cotangentBundleSplit`,
  `Papers.«arxiv-2607.20740».cotangentBundleMerge`,
  `Papers.«arxiv-2607.20740».cotangentBundleSplitEquiv`.
- `Papers.«arxiv-2607.20740».splitCotangentPullback_apply_eq`,
  `Papers.«arxiv-2607.20740».mergeCotangentPullback_apply_eq`,
  `Papers.«arxiv-2607.20740».splitCovariantTensorPullback`,
  `Papers.«arxiv-2607.20740».mergeCovariantTensorPullback`.

## Source correspondence

- `main.tex`: Section 3.1 (`\label{gens}`, `\label{general_som}`,
  `\label{som}`, `\label{som_pfpb}`, `\label{mos_pf}`, `\label{mos_pb}`), Section 3.2
  (`\label{SMidTU}`, `\label{SMidTstarU}`), Section 3.3 (`\label{Spb_Mpf}`, `\label{Mpb_Spf}`).
-/

@[expose] public section

namespace Papers.arxiv_2607_20740

open Bundle Finset Function
open scoped Manifold ContDiff

/-! ### Section 3.1: Point splitting and merging maps -/

section PointMaps

variable {N : ℕ} (U : Fin N → Type*)

/-- **Point splitting map** `s^U_{i_1\dots i_r} : U_1 \times \dots \times U_N \to
U_{i_1} \times \dots \times U_{i_r}` (`eq. 376`), projecting an `N`-tuple onto the sub-tuple
indexed by `i`. -/
def pointSplit {r : ℕ} (i : MultiIndex N r) (u : ∀ n : Fin N, U n) :
    ∀ k : Fin r, U (i.1 k) :=
  fun k ↦ u (i.1 k)

/-- **Single-factor point splitting map** `s^U_n : U_1 \times \dots \times U_N \to U_n`,
extracting the `n`-th component. -/
def pointSplitSingle (n : Fin N) (u : ∀ m : Fin N, U m) : U n :=
  u n

/-- **Point merging map** `m^U_j(\overline{c_j}) : U_j \to U_1 \times \dots \times U_N`
(`eq. 383`), inserting a point `u_j : U_j` into the `j`-th slot of a background point `c`. -/
def pointMerge (j : Fin N) (c : ∀ n : Fin N, U n) (u_j : U j) : ∀ n : Fin N, U n :=
  Function.update c j u_j

@[simp]
theorem pointSplit_apply {r : ℕ} (i : MultiIndex N r) (u : ∀ n : Fin N, U n) (k : Fin r) :
    pointSplit U i u k = u (i.1 k) :=
  rfl

@[simp]
theorem pointSplitSingle_apply (n : Fin N) (u : ∀ m : Fin N, U m) :
    pointSplitSingle U n u = u n :=
  rfl

@[simp]
theorem pointMerge_apply_self (j : Fin N) (c : ∀ n : Fin N, U n) (u_j : U j) :
    pointMerge U j c u_j j = u_j :=
  Function.update_self j u_j c

@[simp]
theorem pointMerge_apply_of_ne {j m : Fin N} (h : m ≠ j) (c : ∀ n : Fin N, U n) (u_j : U j) :
    pointMerge U j c u_j m = c m :=
  Function.update_of_ne h u_j c

@[simp]
theorem pointMerge_self (j : Fin N) (c : ∀ n : Fin N, U n) :
    pointMerge U j c (c j) = c :=
  Function.update_eq_self j c

/-- **General composition `s^U_{i_1\dots i_r} \circ m^U_j(\overline{c_j})`** (`eq. 389`). -/
theorem pointSplit_comp_pointMerge {r : ℕ} (i : MultiIndex N r) (j : Fin N)
    (c : ∀ n : Fin N, U n) (u_j : U j) (k : Fin r) :
    pointSplit U i (pointMerge U j c u_j) k =
      if h : i.1 k = j then h ▸ u_j else c (i.1 k) := by
  by_cases h : i.1 k = j
  · subst h
    simp
  · simp [h]

/-- **Special case `i = j` of `s^U_i \circ m^U_j(\overline{c_j})`** (`eq. 399`):
`s^U_n \circ m^U_n(\overline{c_n}) = \mathrm{id}_{U_n}`. -/
@[simp]
theorem pointSplitSingle_comp_pointMerge_self (n : Fin N) (c : ∀ m : Fin N, U m) :
    pointSplitSingle U n ∘ pointMerge U n c = id := by
  funext u_n
  exact pointMerge_apply_self U n c u_n

/-- **Special case `i \ne j` of `s^U_i \circ m^U_j(\overline{c_j})`** (`eq. 399`):
`s^U_m \circ m^U_n(\overline{c_n}) = \mathrm{const}_{c_m}` for `m \ne n`. -/
theorem pointSplitSingle_comp_pointMerge_of_ne {m n : Fin N} (h : m ≠ n)
    (c : ∀ k : Fin N, U k) :
    pointSplitSingle U m ∘ pointMerge U n c = Function.const (U n) (c m) := by
  funext u_n
  exact pointMerge_apply_of_ne U h c u_n

end PointMaps

/-! ### Smoothness and differential identities on product manifolds -/

noncomputable section SmoothPointMaps

variable {N : ℕ}
  {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (U : Fin N → Type*) [∀ n, TopologicalSpace (U n)] [∀ n, ChartedSpace (H n) (U n)]

/-- Project a tangent vector `v \in T_u(\prod_m U_m)` onto its `n`-th factor `T_{u_n}U_n`. -/
def tangentPiProj {u : ∀ m : Fin N, U m} (v : TangentSpace (ModelWithCorners.pi I) u)
    (n : Fin N) : TangentSpace (I n) (u n) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := E) n v

theorem tangentPiProj_apply {u : ∀ m : Fin N, U m} (v : TangentSpace (ModelWithCorners.pi I) u)
    (n : Fin N) :
    tangentPiProj I U v n = ContinuousLinearMap.proj (R := ℝ) (φ := E) n v :=
  rfl

/-- Embed a factor tangent vector `v \in T_{u_n}U_n` into the `n`-th slot of
`T_u(\prod_m U_m)`. -/
def tangentPiSingle (u : ∀ m : Fin N, U m) (n : Fin N) (v : TangentSpace (I n) (u n)) :
    TangentSpace (ModelWithCorners.pi I) u :=
  ContinuousLinearMap.pi (Pi.single n (ContinuousLinearMap.id ℝ (E n))) v

theorem tangentPiSingle_apply (u : ∀ m : Fin N, U m) (n : Fin N)
    (v : TangentSpace (I n) (u n)) :
    tangentPiSingle I U u n v =
      ContinuousLinearMap.pi (Pi.single n (ContinuousLinearMap.id ℝ (E n))) v :=
  rfl

theorem tangentPiProj_ext {u : ∀ m : Fin N, U m}
    {v₁ v₂ : TangentSpace (ModelWithCorners.pi I) u}
    (h : ∀ n, tangentPiProj I U v₁ n = tangentPiProj I U v₂ n) : v₁ = v₂ := by
  funext n
  exact h n

@[simp]
theorem tangentPiProj_tangentPiSingle_self (u : ∀ m : Fin N, U m) (n : Fin N)
    (v : TangentSpace (I n) (u n)) :
    tangentPiProj I U (tangentPiSingle I U u n v) n = v := by
  let v' : E n := v
  change ContinuousLinearMap.proj n
    ((ContinuousLinearMap.pi (Pi.single n (ContinuousLinearMap.id ℝ (E n)))) v') = v'
  rw [ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, Pi.single_eq_same,
    ContinuousLinearMap.id_apply]

@[simp]
theorem tangentPiProj_tangentPiSingle_of_ne (u : ∀ m : Fin N, U m) {m n : Fin N} (h : m ≠ n)
    (v : TangentSpace (I n) (u n)) :
    tangentPiProj I U (tangentPiSingle I U u n v) m = 0 := by
  let v' : E n := v
  change ContinuousLinearMap.proj m
    ((ContinuousLinearMap.pi (Pi.single n (ContinuousLinearMap.id ℝ (E n)))) v') = 0
  rw [ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, Pi.single_eq_of_ne h,
    zero_apply]

theorem sum_tangentPiSingle_tangentPiProj {u : ∀ m : Fin N, U m}
    (v : TangentSpace (ModelWithCorners.pi I) u) :
    (∑ n : Fin N, tangentPiSingle I U u n (tangentPiProj I U v n)) = v := by
  apply tangentPiProj_ext I U
  intro m
  have hsum : (∑ n : Fin N, (tangentPiSingle I U u n (tangentPiProj I U v n) : ∀ k, E k)) m =
      ∑ n : Fin N, (tangentPiSingle I U u n (tangentPiProj I U v n) : ∀ k, E k) m :=
    Finset.sum_apply m Finset.univ _
  change (∑ n : Fin N, (tangentPiSingle I U u n (tangentPiProj I U v n) : ∀ k, E k)) m =
    tangentPiProj I U v m
  rw [hsum, Finset.sum_eq_single m]
  · exact tangentPiProj_tangentPiSingle_self I U u m (tangentPiProj I U v m)
  · intro n _ hnm
    exact tangentPiProj_tangentPiSingle_of_ne I U u (Ne.symm hnm) (tangentPiProj I U v n)
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Smoothness of `pointSplitSingle`. -/
theorem contMDiff_pointSplitSingle (n : Fin N) {k : WithTop ℕ∞} :
    ContMDiff (ModelWithCorners.pi I) (I n) k (pointSplitSingle U n) :=
  contMDiff_apply

/-- Smoothness of `pointSplit`. -/
theorem contMDiff_pointSplit {r : ℕ} (i : MultiIndex N r) {k : WithTop ℕ∞} :
    ContMDiff (ModelWithCorners.pi I) (ModelWithCorners.pi fun a ↦ I (i.1 a)) k
      (pointSplit U i) :=
  contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply

/-- Smoothness of `pointMerge`. -/
theorem contMDiff_pointMerge (j : Fin N) (c : ∀ n : Fin N, U n) {k : WithTop ℕ∞} :
    ContMDiff (I j) (ModelWithCorners.pi I) k (pointMerge U j c) :=
  TauCeti.contMDiff_update c j

/-- The differential of `pointSplitSingle U n` is `ContinuousLinearMap.proj n`. -/
@[simp]
theorem mfderiv_pointSplitSingle (n : Fin N) (u : ∀ m : Fin N, U m) :
    mfderiv (ModelWithCorners.pi I) (I n) (pointSplitSingle U n) u =
      ContinuousLinearMap.proj n :=
  TauCeti.mfderiv_apply n u

/-- The differential of `pointMerge U n c` is the `n`-th factor inclusion. -/
@[simp]
theorem mfderiv_pointMerge (n : Fin N) (c : ∀ m : Fin N, U m) (u_n : U n) :
    mfderiv (I n) (ModelWithCorners.pi I) (pointMerge U n c) u_n =
      ContinuousLinearMap.pi (Pi.single n (ContinuousLinearMap.id ℝ (E n))) :=
  TauCeti.mfderiv_update c n u_n

/-- **Kronecker-delta push-forward (`i = j` case, `eq. 406`)**:
`(s^U_n \circ m^U_n(\overline{c_n}))_* = \mathrm{id}_{T_{u_n}U_n}`. -/
@[simp]
theorem mfderiv_pointSplitSingle_comp_pointMerge_self (n : Fin N)
    (c : ∀ m : Fin N, U m) (u_n : U n) :
    mfderiv (I n) (I n) (pointSplitSingle U n ∘ pointMerge U n c) u_n =
      ContinuousLinearMap.id ℝ (TangentSpace (I n) u_n) := by
  rw [pointSplitSingle_comp_pointMerge_self, mfderiv_id]

/-- **Kronecker-delta push-forward (`i \ne j` case, `eq. 406`)**:
`(s^U_m \circ m^U_n(\overline{c_n}))_* = 0` for `m \ne n`. -/
theorem mfderiv_pointSplitSingle_comp_pointMerge_of_ne {m n : Fin N} (h : m ≠ n)
    (c : ∀ k : Fin N, U k) (u_n : U n) :
    mfderiv (I n) (I m) (pointSplitSingle U m ∘ pointMerge U n c) u_n = 0 := by
  rw [pointSplitSingle_comp_pointMerge_of_ne U h c]
  exact mfderiv_const

/-- Push-forward of `s^U_{i_1\dots i_r} \circ m^U_n(\overline{c_n})` applied to a tangent vector
`v \in T_{u_n}U_n` (`eqs. 389, 872, 877`). -/
theorem mfderiv_pointSplit_comp_pointMerge_apply {r : ℕ} (i : MultiIndex N r) (n : Fin N)
    (c : ∀ m : Fin N, U m) (u_n : U n) (v : TangentSpace (I n) u_n) (a : Fin r) :
    (mfderiv (I n) (ModelWithCorners.pi fun k ↦ I (i.1 k))
        (pointSplit U i ∘ pointMerge U n c) u_n v) a =
      if h : i.1 a = n then h ▸ v else 0 := by
  have hcomp : pointSplit U i ∘ pointMerge U n c =
      fun x : U n ↦ fun b : Fin r ↦ (pointSplitSingle U (i.1 b) ∘ pointMerge U n c) x := rfl
  have hdiff : ∀ b : Fin r, MDifferentiableAt (I n) (I (i.1 b))
      (fun x : U n ↦ (pointSplitSingle U (i.1 b) ∘ pointMerge U n c) x) u_n := fun b ↦
    ((contMDiff_pointSplitSingle I U (i.1 b) (k := ∞)).comp
      (contMDiff_pointMerge I U n c (k := ∞))).mdifferentiable (by simp) u_n
  rw [hcomp, TauCeti.mfderiv_pi hdiff]
  change (mfderiv (I n) (I (i.1 a)) (pointSplitSingle U (i.1 a) ∘ pointMerge U n c) u_n) v = _
  by_cases h : i.1 a = n
  · subst h
    rw [dite_eq_left_of_eq_true (eq_true rfl), mfderiv_pointSplitSingle_comp_pointMerge_self]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h),
      mfderiv_pointSplitSingle_comp_pointMerge_of_ne I U h]
    rfl

/-- **Projector formula for `(m^U_n(\overline{c_n}) \circ s^U_n)_*`**: on
`T_u(\prod_m U_m)`, `(m^U_n(\overline{c_n}) \circ s^U_n)_*(v)` keeps the `n`-th component `v n`
and zeroes all other components. -/
theorem mfderiv_pointMerge_comp_pointSplitSingle_apply (n : Fin N)
    (c : ∀ m : Fin N, U m) (u : ∀ m : Fin N, U m)
    (v : TangentSpace (ModelWithCorners.pi I) u) :
    mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge U n c ∘ pointSplitSingle U n) u v =
      tangentPiSingle I U (pointMerge U n c (u n)) n (tangentPiProj I U v n) := by
  rw [mfderiv_comp u
      ((contMDiff_pointMerge I U n c (k := ∞)).mdifferentiable (by simp) _)
      ((contMDiff_pointSplitSingle I U n (k := ∞)).mdifferentiable (by simp) _)]
  funext m
  dsimp only [ContinuousLinearMap.comp_apply, tangentPiSingle, tangentPiProj]
  rw [mfderiv_pointMerge, mfderiv_pointSplitSingle]
  rfl

/-- **Resolution of the identity on tangent spaces** (`eq. 415`):
`\sum_{n=1}^N (m^U_n(\overline{c_n}) \circ s^U_n)_* = \mathrm{id}_{T_u(\prod_m U_m)}`. -/
theorem sum_mfderiv_pointMerge_comp_pointSplitSingle
    (c : Fin N → ∀ m : Fin N, U m) (u : ∀ m : Fin N, U m)
    (v : TangentSpace (ModelWithCorners.pi I) u) :
    (∑ n : Fin N, (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge U n (c n) ∘ pointSplitSingle U n) u v : ∀ m : Fin N, E m)) = v := by
  funext m
  have hsum : (∑ n : Fin N, (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge U n (c n) ∘ pointSplitSingle U n) u v : ∀ k : Fin N, E k)) m =
      ∑ n : Fin N, (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge U n (c n) ∘ pointSplitSingle U n) u v : ∀ k : Fin N, E k) m :=
    Finset.sum_apply m Finset.univ _
  rw [hsum, Finset.sum_eq_single m]
  · rw [mfderiv_pointMerge_comp_pointSplitSingle_apply]
    exact tangentPiProj_tangentPiSingle_self I U _ m (tangentPiProj I U v m)
  · intro n _ hnm
    rw [mfderiv_pointMerge_comp_pointSplitSingle_apply]
    exact tangentPiProj_tangentPiSingle_of_ne I U _ (Ne.symm hnm) (tangentPiProj I U v n)
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- **Resolution of the identity on cotangent spaces** (`eq. 419`):
`\sum_{n=1}^N (m^U_n(\overline{c_n}) \circ s^U_n)^* \alpha = \alpha`. -/
theorem sum_cotangentPullback_pointMerge_comp_pointSplitSingle
    (c : Fin N → ∀ m : Fin N, U m) (u : ∀ m : Fin N, U m)
    (α : TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ)
    (v : TangentSpace (ModelWithCorners.pi I) u) :
    (∑ n : Fin N, α (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge U n (c n) ∘ pointSplitSingle U n) u v)) = α v := by
  have hlin : (∑ n : Fin N, α (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge U n (c n) ∘ pointSplitSingle U n) u v)) =
      α (∑ n : Fin N, (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
        (pointMerge U n (c n) ∘ pointSplitSingle U n) u v : ∀ m : Fin N, E m)) :=
    (map_sum α (fun n ↦ (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I)
      (pointMerge U n (c n) ∘ pointSplitSingle U n) u v : ∀ m : Fin N, E m)) Finset.univ).symm
  exact hlin.trans (congrArg α (sum_mfderiv_pointMerge_comp_pointSplitSingle I U c u v))

/-! ### Section 3.2: Splitting and merging push-forwards and pull-backs -/

/-- **Splitting push-forward** `S^U_\times : T_u(\prod_n U_n) \toₗ[ℝ] \prod_n T_{u_n} U_n`,
defined by `S^U_\times(A) = (s^U_{1*}A, \dots, s^U_{N*}A)`. -/
def splitTangentPushforward (u : ∀ n : Fin N, U n) :
    TangentSpace (ModelWithCorners.pi I) u →ₗ[ℝ] ∀ n : Fin N, TangentSpace (I n) (u n) where
  toFun A n := tangentPiProj I U A n
  map_add' A B := funext fun n ↦
    map_add (ContinuousLinearMap.proj (R := ℝ) (φ := E) n) A B
  map_smul' r A := funext fun n ↦
    map_smul (ContinuousLinearMap.proj (R := ℝ) (φ := E) n) r A

/-- **Merging push-forward** `M^U_\times : (\prod_n T_{u_n} U_n) \toₗ[ℝ] T_u(\prod_n U_n)`,
defined by `M^U_\times(A_1,\dots,A_N) = \sum_{j=1}^N m^U_j(\overline{u_j})_* A_j`. -/
def mergeTangentPushforward (u : ∀ n : Fin N, U n) :
    (∀ n : Fin N, TangentSpace (I n) (u n)) →ₗ[ℝ] TangentSpace (ModelWithCorners.pi I) u where
  toFun A := ∑ j : Fin N, tangentPiSingle I U u j (A j)
  map_add' A B := by
    change (∑ j : Fin N, tangentPiSingle I U u j (A j + B j)) =
      (∑ j : Fin N, tangentPiSingle I U u j (A j)) +
        ∑ j : Fin N, tangentPiSingle I U u j (B j)
    have hterm : ∀ j : Fin N, tangentPiSingle I U u j (A j + B j) =
        tangentPiSingle I U u j (A j) + tangentPiSingle I U u j (B j) := fun j ↦
      map_add (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ (E j)))) _ _
    simp_rw [hterm]
    exact Finset.sum_add_distrib
  map_smul' r A := by
    change (∑ j : Fin N, tangentPiSingle I U u j (r • A j)) =
      r • ∑ j : Fin N, tangentPiSingle I U u j (A j)
    have hterm : ∀ j : Fin N, tangentPiSingle I U u j (r • A j) =
        r • tangentPiSingle I U u j (A j) := fun j ↦
      map_smul (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ (E j)))) r _
    simp_rw [hterm]
    exact Finset.smul_sum.symm

@[simp]
theorem splitTangentPushforward_apply (u : ∀ n : Fin N, U n)
    (A : TangentSpace (ModelWithCorners.pi I) u) (n : Fin N) :
    splitTangentPushforward I U u A n = tangentPiProj I U A n :=
  rfl

@[simp]
theorem mergeTangentPushforward_apply (u : ∀ n : Fin N, U n)
    (A : ∀ n : Fin N, TangentSpace (I n) (u n)) :
    mergeTangentPushforward I U u A = ∑ j : Fin N, tangentPiSingle I U u j (A j) :=
  rfl

theorem tangentPiProj_mergeTangentPushforward (u : ∀ n : Fin N, U n)
    (A : ∀ n : Fin N, TangentSpace (I n) (u n)) (n : Fin N) :
    tangentPiProj I U (mergeTangentPushforward I U u A) n = A n := by
  dsimp only [mergeTangentPushforward, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : (∑ j : Fin N, (tangentPiSingle I U u j (A j) : ∀ k, E k)) n =
      ∑ j : Fin N, (tangentPiSingle I U u j (A j) : ∀ k, E k) n :=
    Finset.sum_apply n Finset.univ _
  change (∑ j : Fin N, (tangentPiSingle I U u j (A j) : ∀ k, E k)) n = A n
  rw [hsum, Finset.sum_eq_single n]
  · exact tangentPiProj_tangentPiSingle_self I U u n (A n)
  · intro j _ hjn
    exact tangentPiProj_tangentPiSingle_of_ne I U u (Ne.symm hjn) (A j)
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- **Left inverse identity `S^U_\times \circ M^U_\times = \mathrm{id}`** (`eq. 444`). -/
theorem splitTangentPushforward_mergeTangentPushforward (u : ∀ n : Fin N, U n)
    (A : ∀ n : Fin N, TangentSpace (I n) (u n)) :
    splitTangentPushforward I U u (mergeTangentPushforward I U u A) = A := by
  funext n
  exact tangentPiProj_mergeTangentPushforward I U u A n

/-- **Right inverse identity `M^U_\times \circ S^U_\times = \mathrm{id}`** (`eq. 444`). -/
theorem mergeTangentPushforward_splitTangentPushforward (u : ∀ n : Fin N, U n)
    (A : TangentSpace (ModelWithCorners.pi I) u) :
    mergeTangentPushforward I U u (splitTangentPushforward I U u A) = A :=
  sum_tangentPiSingle_tangentPiProj I U A

/-- Linear isomorphism `T_u(\prod_n U_n) \simeqₗ[ℝ] \prod_n T_{u_n} U_n` witnessed by
`S^U_\times` and `M^U_\times`. -/
def tangentSplitEquiv (u : ∀ n : Fin N, U n) :
    TangentSpace (ModelWithCorners.pi I) u ≃ₗ[ℝ] ∀ n : Fin N, TangentSpace (I n) (u n) :=
  { splitTangentPushforward I U u with
    invFun := mergeTangentPushforward I U u
    left_inv := mergeTangentPushforward_splitTangentPushforward I U u
    right_inv := splitTangentPushforward_mergeTangentPushforward I U u }

/-- **Splitting pull-back** `S^{U\times} : T^*_u(\prod_n U_n) \toₗ[ℝ] \prod_n T^*_{u_n} U_n`,
defined by `S^{U\times}(\alpha) = (m^U_1(\overline{u_1})^*\alpha, \dots,
m^U_N(\overline{u_N})^*\alpha)`. -/
def splitCotangentPullback (u : ∀ n : Fin N, U n) :
    (TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ) →ₗ[ℝ]
      ∀ n : Fin N, (TangentSpace (I n) (u n) →L[ℝ] ℝ) where
  toFun α n := α.comp (ContinuousLinearMap.pi (Pi.single n (ContinuousLinearMap.id ℝ (E n))))
  map_add' _ _ := funext fun _ ↦ ContinuousLinearMap.add_comp _ _ _
  map_smul' _ _ := funext fun _ ↦ ContinuousLinearMap.smul_comp _ _ _

/-- **Merging pull-back** `M^{U\times} : (\prod_n T^*_{u_n} U_n) \toₗ[ℝ] T^*_u(\prod_n U_n)`,
defined by `M^{U\times}(\alpha_1,\dots,\alpha_N) = \sum_{i=1}^N s^U_i{}^*(\alpha_i)`. -/
def mergeCotangentPullback (u : ∀ n : Fin N, U n) :
    (∀ n : Fin N, (TangentSpace (I n) (u n) →L[ℝ] ℝ)) →ₗ[ℝ]
      (TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ) where
  toFun α := ∑ i : Fin N, (α i).comp (ContinuousLinearMap.proj i)
  map_add' α β := by
    change (∑ i : Fin N, (α i + β i).comp (ContinuousLinearMap.proj i)) =
      (∑ i : Fin N, (α i).comp (ContinuousLinearMap.proj i)) +
        ∑ i : Fin N, (β i).comp (ContinuousLinearMap.proj i)
    simp only [ContinuousLinearMap.add_comp]
    exact Finset.sum_add_distrib
  map_smul' r α := by
    change (∑ i : Fin N, (r • α i).comp (ContinuousLinearMap.proj i)) =
      r • ∑ i : Fin N, (α i).comp (ContinuousLinearMap.proj i)
    simp only [ContinuousLinearMap.smul_comp]
    exact Finset.smul_sum.symm

@[simp]
theorem splitCotangentPullback_apply (u : ∀ n : Fin N, U n)
    (α : TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ) (n : Fin N)
    (v : TangentSpace (I n) (u n)) :
    splitCotangentPullback I U u α n v = α (tangentPiSingle I U u n v) :=
  rfl

@[simp]
theorem mergeCotangentPullback_apply (u : ∀ n : Fin N, U n)
    (α : ∀ n : Fin N, (TangentSpace (I n) (u n) →L[ℝ] ℝ))
    (A : TangentSpace (ModelWithCorners.pi I) u) :
    mergeCotangentPullback I U u α A = ∑ i : Fin N, α i (tangentPiProj I U A i) := by
  dsimp only [mergeCotangentPullback, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_apply]
  rfl

/-- **Left inverse identity `S^{U\times} \circ M^{U\times} = \mathrm{id}`** (`eq. 461`). -/
theorem splitCotangentPullback_mergeCotangentPullback (u : ∀ n : Fin N, U n)
    (α : ∀ n : Fin N, (TangentSpace (I n) (u n) →L[ℝ] ℝ)) :
    splitCotangentPullback I U u (mergeCotangentPullback I U u α) = α := by
  funext n
  ext v
  rw [splitCotangentPullback_apply, mergeCotangentPullback_apply]
  rw [Finset.sum_eq_single n]
  · rw [tangentPiProj_tangentPiSingle_self]
  · intro i _ hin
    rw [tangentPiProj_tangentPiSingle_of_ne I U u hin, map_zero]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- **Right inverse identity `M^{U\times} \circ S^{U\times} = \mathrm{id}`** (`eq. 461`). -/
theorem mergeCotangentPullback_splitCotangentPullback (u : ∀ n : Fin N, U n)
    (α : TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ) :
    mergeCotangentPullback I U u (splitCotangentPullback I U u α) = α := by
  ext A
  rw [mergeCotangentPullback_apply]
  simp only [splitCotangentPullback_apply, ← map_sum]
  exact congrArg α (sum_tangentPiSingle_tangentPiProj I U A)

/-- Linear isomorphism `T^*_u(\prod_n U_n) \simeqₗ[ℝ] \prod_n T^*_{u_n} U_n` witnessed by
`S^{U\times}` and `M^{U\times}`. -/
def cotangentSplitEquiv (u : ∀ n : Fin N, U n) :
    (TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ) ≃ₗ[ℝ]
      ∀ n : Fin N, (TangentSpace (I n) (u n) →L[ℝ] ℝ) :=
  { splitCotangentPullback I U u with
    invFun := mergeCotangentPullback I U u
    left_inv := mergeCotangentPullback_splitCotangentPullback I U u
    right_inv := splitCotangentPullback_mergeCotangentPullback I U u }

/-! ### Total-space cotangent bundle splitting and merging -/

/-- **Total-space splitting pull-back** `S^{U\times} : T^*(\prod_n U_n) \to \prod_n T^*U_n`,
restricting a covector `z` over `u` to its restrictions along the slice insertions
`m^U_n(\overline{u_n})`. -/
def cotangentBundleSplit
    (z : TauCeti.CotangentBundle (ModelWithCorners.pi I) (∀ n : Fin N, U n)) :
    ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n) :=
  fun n ↦ TotalSpace.mk' (E n →L[ℝ] ℝ) (z.proj n) (splitCotangentPullback I U z.proj z.2 n)

/-- **Total-space merging pull-back** `M^{U\times} : (\prod_n T^*U_n) \to T^*(\prod_n U_n)`,
combining factor covectors `(w_1, \dots, w_N)` into `\sum_{n=1}^N s^U_n{}^*(w_n)`. -/
def cotangentBundleMerge
    (w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n)) :
    TauCeti.CotangentBundle (ModelWithCorners.pi I) (∀ n : Fin N, U n) :=
  TotalSpace.mk' ((∀ n : Fin N, E n) →L[ℝ] ℝ) (fun n ↦ (w n).proj)
    (mergeCotangentPullback I U (fun n ↦ (w n).proj) fun n ↦ (w n).2)

@[simp]
theorem proj_cotangentBundleSplit
    (z : TauCeti.CotangentBundle (ModelWithCorners.pi I) (∀ n : Fin N, U n)) (n : Fin N) :
    (cotangentBundleSplit I U z n).proj = z.proj n :=
  rfl

@[simp]
theorem proj_cotangentBundleMerge
    (w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n)) :
    (cotangentBundleMerge I U w).proj = fun n ↦ (w n).proj :=
  rfl

theorem cotangentBundleMerge_def
    (w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n)) :
    cotangentBundleMerge I U w =
      TotalSpace.mk' ((∀ n : Fin N, E n) →L[ℝ] ℝ) (fun n ↦ (w n).proj)
        (mergeCotangentPullback I U (fun n ↦ (w n).proj) fun n ↦ (w n).2) :=
  rfl

@[simp]
theorem fiber_cotangentBundleMerge
    (w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n)) :
    (cotangentBundleMerge I U w).2 =
      mergeCotangentPullback I U (fun n ↦ (w n).proj) fun n ↦ (w n).2 :=
  rfl

@[simp]
theorem cotangentBundleMerge_cotangentBundleSplit
    (z : TauCeti.CotangentBundle (ModelWithCorners.pi I) (∀ n : Fin N, U n)) :
    cotangentBundleMerge I U (cotangentBundleSplit I U z) = z :=
  TauCeti.CotangentBundle.ext rfl fun v ↦
    DFunLike.congr_fun (mergeCotangentPullback_splitCotangentPullback I U z.proj z.2) v

@[simp]
theorem cotangentBundleSplit_cotangentBundleMerge
    (w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n)) :
    cotangentBundleSplit I U (cotangentBundleMerge I U w) = w := by
  funext n
  exact TauCeti.CotangentBundle.ext rfl fun v ↦
    DFunLike.congr_fun
      (congrFun (splitCotangentPullback_mergeCotangentPullback I U (fun k ↦ (w k).proj)
        (fun k ↦ (w k).2)) n) v

/-- Total-space equivalence `T^*(\prod_n U_n) \simeq \prod_n T^*U_n`. -/
def cotangentBundleSplitEquiv :
    TauCeti.CotangentBundle (ModelWithCorners.pi I) (∀ n : Fin N, U n) ≃
      ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n) where
  toFun := cotangentBundleSplit I U
  invFun := cotangentBundleMerge I U
  left_inv := cotangentBundleMerge_cotangentBundleSplit I U
  right_inv := cotangentBundleSplit_cotangentBundleMerge I U

/-- Smoothness of `cotangentBundleSplit : T^*(\prod_n U_n) \to \prod_n T^*U_n`. -/
theorem contMDiff_cotangentBundleSplit [∀ n, IsManifold (I n) ∞ (U n)] :
    ContMDiff ((ModelWithCorners.pi I).prod 𝓘(ℝ, (∀ n : Fin N, E n) →L[ℝ] ℝ))
      (ModelWithCorners.pi fun n ↦ (I n).prod 𝓘(ℝ, E n →L[ℝ] ℝ)) ∞
      (cotangentBundleSplit I U) := by
  have hπ : ContMDiff ((ModelWithCorners.pi I).prod 𝓘(ℝ, (∀ n : Fin N, E n) →L[ℝ] ℝ))
      (ModelWithCorners.pi I) ∞
      fun z : TauCeti.CotangentBundle (ModelWithCorners.pi I) (∀ n : Fin N, U n) ↦ z.proj :=
    contMDiff_proj _
  refine contMDiff_pi_iff.2 fun n ↦ ?_
  have h0 : ContMDiff ((ModelWithCorners.pi I).prod 𝓘(ℝ, (∀ n : Fin N, E n) →L[ℝ] ℝ))
      ((I n).prod 𝓘(ℝ, E n →L[ℝ] ℝ)) ∞
      (fun z' : TauCeti.CotangentBundle (ModelWithCorners.pi I) (∀ n : Fin N, U n) ↦
        (TotalSpace.mk' (E n →L[ℝ] ℝ) (E := fun x : U n ↦ TangentSpace (I n) x →L[ℝ] ℝ) (z'.proj n)
          (z'.2 ∘L mfderiv (I n) (ModelWithCorners.pi I) (pointMerge U n z'.proj) (z'.proj n)) :
          TauCeti.CotangentBundle (I n) (U n))) := by
    intro z
    refine TauCeti.CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry (Ψ := id) (n := ∞)
      (fun z' ↦ (pointMerge_self U n z'.proj).symm)
      contMDiffAt_id ((contMDiff_pointSplitSingle I U n).comp hπ z) ?_ (by simp)
    refine contMDiffAt_pi_iff.2 fun m ↦ ?_
    rcases eq_or_ne m n with rfl | hmn
    · simp only [Function.uncurry_def, pointMerge, Function.update_self]
      exact contMDiffAt_snd
    · simp only [Function.uncurry_def, pointMerge, Function.update_of_ne hmn]
      exact ((contMDiff_pointSplitSingle I U m).comp (hπ.comp contMDiff_fst)).contMDiffAt
  refine h0.congr fun z' ↦ ?_
  refine TauCeti.CotangentBundle.ext rfl fun v ↦ ?_
  simp only [cotangentBundleSplit, splitCotangentPullback, mfderiv_pointMerge,
    LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- Smoothness of `cotangentBundleMerge : (\prod_n T^*U_n) \to T^*(\prod_n U_n)`. -/
theorem contMDiff_cotangentBundleMerge [∀ n, IsManifold (I n) ∞ (U n)] :
    ContMDiff (ModelWithCorners.pi fun n ↦ (I n).prod 𝓘(ℝ, E n →L[ℝ] ℝ))
      ((ModelWithCorners.pi I).prod 𝓘(ℝ, (∀ n : Fin N, E n) →L[ℝ] ℝ)) ∞
      (cotangentBundleMerge I U) := by
  have hbase : ContMDiff (ModelWithCorners.pi fun n ↦ (I n).prod 𝓘(ℝ, E n →L[ℝ] ℝ))
      (ModelWithCorners.pi I) ∞
      fun w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n) ↦ fun n ↦ (w n).proj :=
    contMDiff_pi_iff.2 fun n ↦ (contMDiff_proj _).comp contMDiff_apply
  have hsum := ContMDiff.sum_sectionAlong (𝕜 := ℝ) (n := ∞)
    (F := (∀ n : Fin N, E n) →L[ℝ] ℝ)
    (V := fun u : ∀ n : Fin N, U n ↦ TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ)
    Finset.univ
    (fun a (w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n)) ↦
      (w a).2 ∘L mfderiv (ModelWithCorners.pi I) (I a)
        (pointSplitSingle U a) (fun m ↦ (w m).proj))
    hbase
    (fun a _ ↦ TauCeti.CotangentBundle.contMDiff_mk_comp_mfderiv
      (Ψ := fun w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n) ↦ w a)
      (g := fun w : ∀ n : Fin N, TauCeti.CotangentBundle (I n) (U n) ↦ fun m ↦ (w m).proj)
      (f := pointSplitSingle U a) (n := ∞) (fun _ ↦ rfl) contMDiff_apply hbase
      (contMDiff_pointSplitSingle I U a) (by simp))
  refine hsum.congr fun w ↦ ?_
  refine TauCeti.CotangentBundle.ext rfl fun v ↦ ?_
  simp only [cotangentBundleMerge, mergeCotangentPullback, mfderiv_pointSplitSingle,
    LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-! ### Section 3.3: Duality and `(0, p)`-tensor pull-backs -/

/-- Natural pairing `(\alpha_1, \dots, \alpha_N)(A_1, \dots, A_N) := \sum_{n=1}^N \alpha_n(A_n)`
between the split cotangent and split tangent spaces (`eq. 429`). -/
def splitCotangentPairing (u : ∀ n : Fin N, U n)
    (α : ∀ n : Fin N, (TangentSpace (I n) (u n) →L[ℝ] ℝ))
    (A : ∀ n : Fin N, TangentSpace (I n) (u n)) : ℝ :=
  ∑ n : Fin N, α n (A n)

/-- **Duality of `S^{U\times}` and `M^U_\times`** (`eq. 469`):
`(S^{U\times}\alpha)(A_1,\dots,A_N) = \alpha(M^U_\times(A_1,\dots,A_N))`. -/
theorem splitCotangentPullback_apply_eq (u : ∀ n : Fin N, U n)
    (α : TangentSpace (ModelWithCorners.pi I) u →L[ℝ] ℝ)
    (A : ∀ n : Fin N, TangentSpace (I n) (u n)) :
    splitCotangentPairing I U u (splitCotangentPullback I U u α) A =
      α (mergeTangentPushforward I U u A) := by
  dsimp only [splitCotangentPairing, splitCotangentPullback, mergeTangentPushforward,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  rfl

/-- **Duality of `M^{U\times}` and `S^U_\times`** (`eq. 473`):
`(M^{U\times}(\alpha_1,\dots,\alpha_N))(A) = (\alpha_1,\dots,\alpha_N)(S^U_\times A)`. -/
theorem mergeCotangentPullback_apply_eq (u : ∀ n : Fin N, U n)
    (α : ∀ n : Fin N, (TangentSpace (I n) (u n) →L[ℝ] ℝ))
    (A : TangentSpace (ModelWithCorners.pi I) u) :
    mergeCotangentPullback I U u α A =
      splitCotangentPairing I U u α (splitTangentPushforward I U u A) := by
  dsimp only [mergeCotangentPullback, splitCotangentPairing, splitTangentPushforward,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_apply]
  rfl

/-- **Splitting pull-back of a merged `(0, p)`-tensor** (`eq. 483`):
`(S^{U\times}\Omega)(A^{(1)}, \dots, A^{(p)}) :=
\Omega(M^U_\times A^{(1)}, \dots, M^U_\times A^{(p)})`. -/
def splitCovariantTensorPullback {p : ℕ} (u : ∀ n : Fin N, U n)
    (Ω : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin p ↦ TangentSpace (ModelWithCorners.pi I) u) ℝ) :
    MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin p ↦ ∀ n : Fin N, TangentSpace (I n) (u n)) ℝ :=
  Ω.compLinearMap fun _ ↦ mergeTangentPushforward I U u

/-- **Merging pull-back of a split `(0, p)`-tensor** (`eq. 490`):
`(M^{U\times}\Omega)(A^{(1)}, \dots, A^{(p)}) :=
\Omega(S^U_\times A^{(1)}, \dots, S^U_\times A^{(p)})`. -/
def mergeCovariantTensorPullback {p : ℕ} (u : ∀ n : Fin N, U n)
    (Ω : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin p ↦ ∀ n : Fin N, TangentSpace (I n) (u n)) ℝ) :
    MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin p ↦ TangentSpace (ModelWithCorners.pi I) u) ℝ :=
  Ω.compLinearMap fun _ ↦ splitTangentPushforward I U u

/-- `S^{U\times} \circ M^{U\times} = \mathrm{id}` on `(0, p)`-tensors. -/
theorem splitCovariantTensorPullback_mergeCovariantTensorPullback {p : ℕ} (u : ∀ n : Fin N, U n)
    (Ω : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin p ↦ ∀ n : Fin N, TangentSpace (I n) (u n)) ℝ) :
    splitCovariantTensorPullback I U u (mergeCovariantTensorPullback I U u Ω) = Ω := by
  ext A
  simp only [splitCovariantTensorPullback, mergeCovariantTensorPullback,
    MultilinearMap.compLinearMap_apply]
  congr 1
  funext k
  exact splitTangentPushforward_mergeTangentPushforward I U u (A k)

/-- `M^{U\times} \circ S^{U\times} = \mathrm{id}` on `(0, p)`-tensors. -/
theorem mergeCovariantTensorPullback_splitCovariantTensorPullback {p : ℕ} (u : ∀ n : Fin N, U n)
    (Ω : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin p ↦ TangentSpace (ModelWithCorners.pi I) u) ℝ) :
    mergeCovariantTensorPullback I U u (splitCovariantTensorPullback I U u Ω) = Ω := by
  ext A
  simp only [splitCovariantTensorPullback, mergeCovariantTensorPullback,
    MultilinearMap.compLinearMap_apply]
  congr 1
  funext k
  exact mergeTangentPushforward_splitTangentPushforward I U u (A k)

end SmoothPointMaps

end Papers.arxiv_2607_20740
