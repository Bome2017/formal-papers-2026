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

public import Papers.arxiv_2607_20740.HighResDirac

/-!
# Topological Interconnection Refinement of the High-Resolution Dirac Structure

This module formalizes Section 4.4 of Kaja Krhac and Frederic P. Schuller,
*High-resolution decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`,
`eqs. 942–1017`):

1. **Open port-Hamiltonian systems and power balance (`eq. 942`)**:
   - `OpenPortFiber` (`T^*T^*M \oplus TT^*M \oplus E^* \oplus E`), `IsIsotropicOpenSubspace`, and
     `deriv_energy_add_external_power_eq_zero` (`(H \circ x)'(t) + u(t)(y(t)) = 0`).
2. **Constituent Dirac structures (`eqs. 971, 994`)**:
   - Single-factor symplectic open Dirac structures `singleFactorOpenDiracFiber`
     (`\mathscr{D}_{\omega_n}`, `eq. 971`) with isotropy `singleFactorOpenDirac_isotropic`
     (`eq. 961`) and half-rank `singleFactorOpenDiracEffortEquiv` (`eq. 978`).
   - Higher-rank junction Dirac structures `higherRankJunctionDiracFiber`
     (`\mathscr{D}_{i_1\dots i_r}`, `eq. 994`) for `r \ge 2`, with isotropy
     `higherRankJunctionDirac_isotropic` (`eq. 991`) and half-rank
     `higherRankJunctionDiracEquiv`.
3. **Pure topological interconnection Dirac structure and network equivalence (`eqs. 1003, 1017`)**:
   - Repaired interconnection Dirac structure `interconnectionDiracFiber`
     (`\mathscr{D}_{\mathrm{int}}`, summing over `2 \le |\alpha|` in the `-v_n` equation), with
     isotropy `interconnectionDirac_isotropic` and half-rank `interconnectionDiracHalfEquiv`.
   - Equivalence `mem_highResDiracFiber_iff_interconnected` showing that the interconnected
     network `interconnectedDiracSet` (`eq. 1017`) reproduces `\mathscr{D}_N` (`eq. 870`).

## Main declarations

- `Papers.«arxiv-2607.20740».OpenPortFiber`,
  `Papers.«arxiv-2607.20740».IsIsotropicOpenSubspace`,
  `Papers.«arxiv-2607.20740».deriv_energy_add_external_power_eq_zero`.
- `Papers.«arxiv-2607.20740».singleFactorOpenDiracFiber`,
  `Papers.«arxiv-2607.20740».singleFactorOpenDirac_isotropic`,
  `Papers.«arxiv-2607.20740».finrank_singleFactorOpenDirac_mul_two`.
- `Papers.«arxiv-2607.20740».higherRankJunctionDiracFiber`,
  `Papers.«arxiv-2607.20740».higherRankJunctionDirac_isotropic`,
  `Papers.«arxiv-2607.20740».finrank_higherRankJunctionDirac_mul_two`.
- `Papers.«arxiv-2607.20740».interconnectionDiracFiber`,
  `Papers.«arxiv-2607.20740».interconnectionDirac_isotropic`,
  `Papers.«arxiv-2607.20740».finrank_interconnectionDirac_mul_two`,
  `Papers.«arxiv-2607.20740».interconnectedDiracSet`,
  `Papers.«arxiv-2607.20740».mem_highResDiracFiber_iff_interconnected`.

## Source correspondence

- `main.tex`: Section 4.4 (`\label{sec:refinement}`,
  `\label{uncoupled}`, `\label{littleomD}`, `\label{refinedfis}`, `\label{onejuncD}`,
  `\label{interD}`, `\label{totD}`). See `README.md#formalization-notes` for the summation-range
  adjustment in `\mathscr{D}_{\mathrm{int}}`.
-/

@[expose] public section

noncomputable section

open Bundle Finset Manifold TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2607_20740

/-! ### Open port-Hamiltonian systems and power balance (`eq. 942`) -/

section OpenPort

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Fiber of an extended open port space `T^*T^*M \oplus TT^*M \oplus E^* \oplus E` over
`z \in T^*M`, pairing energy-storage variables `(e, f)` with external port variables `(u, y)`. -/
abbrev OpenPortFiber (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z : CotangentBundle I M) : Type _ :=
  LowResPortFiber I M z × ((V →L[ℝ] ℝ) × V)

/-- Isotropy condition `e(f) + u(y) = 0` for an open Dirac fiber subspace. -/
def IsIsotropicOpenSubspace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : CotangentBundle I M} (D : Submodule ℝ (OpenPortFiber I M V z)) : Prop :=
  ∀ p ∈ D, p.1.1 p.1.2 + p.2.1 p.2.2 = 0

/-- **Open port-Hamiltonian power balance (`eq. 942`)**:
along any differentiable trajectory `x : \mathbb{R} \to T^*M` satisfying
`(dH_{x(t)}, \dot x(t), u(t), y(t)) \in \mathscr{D}_{x(t)}` for an isotropic open Dirac structure
`\mathscr{D}`, the rate of change of stored energy balances the external power flow:
`\frac{d}{dt}(H \circ x)(t) + u(t)(y(t)) = 0`. -/
theorem deriv_energy_add_external_power_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ham : CotangentBundle I M → ℝ} {x : ℝ → CotangentBundle I M} {t : ℝ}
    (hH : MDifferentiableAt (cotangentModel I) 𝓘(ℝ) Ham (x t))
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel I) x t)
    {D : Submodule ℝ (OpenPortFiber I M V (x t))} (hIso : IsIsotropicOpenSubspace I M D)
    {uV : V →L[ℝ] ℝ} {yV : V}
    (hmem : ((hamiltonianDiff I M Ham (x t), curveVelocity I M x t), (uV, yV)) ∈ D) :
    deriv (Ham ∘ x) t + uV yV = 0 := by
  rw [deriv_comp_eq_hamiltonianDiff_apply_curveVelocity I M hH hx]
  exact hIso _ hmem

end OpenPort

/-! ### Constituent Dirac structures and topological interconnection (`eqs. 971–1017`) -/

section Refinement

variable {N : ℕ} {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (Q : Fin N → Type*) [∀ n, TopologicalSpace (Q n)] [∀ n, ChartedSpace (H n) (Q n)]
  [∀ n, IsManifold (I n) ∞ (Q n)]

/-- Canonical identification of the `1`-tuple tangent fiber
`T_{s_{\{n\}}(z)}(T^*Q_n)^1` with `T_{z_n}(T^*Q_n)`. -/
def rankOneTangentEquiv (z : SplitPhaseSpace I Q) (n : Fin N) :
    TangentSpace (subPhaseModel I (rankOneMultiIndex n))
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) z) ≃ₗ[ℝ]
      TangentSpace (cotangentModel (I n)) (z n) where
  toFun v := v ⟨0, Nat.zero_lt_one⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := fun _ ↦ v
  left_inv v := by
    funext a
    obtain rfl : a = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim a ⟨0, Nat.zero_lt_one⟩
    rfl
  right_inv _ := rfl

/-- Canonical identification of the `1`-tuple covector fiber
`T^*_{s_{\{n\}}(z)}(T^*Q_n)^1` with `T^*_{z_n}(T^*Q_n)`. -/
def rankOneCovectorEquiv (z : SplitPhaseSpace I Q) (n : Fin N) :
    (TangentSpace (subPhaseModel I (rankOneMultiIndex n))
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) z) →L[ℝ] ℝ) ≃ₗ[ℝ]
      (TangentSpace (cotangentModel (I n)) (z n) →L[ℝ] ℝ) where
  toFun e := subFactorCovectorPullback I Q z (rankOneMultiIndex n) n e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun e := e.comp (ContinuousLinearMap.proj (⟨0, Nat.zero_lt_one⟩ : Fin 1))
  left_inv e := by
    ext v
    have hv : subFactorTangentPushforward I Q z (rankOneMultiIndex n) n
        (v ⟨0, Nat.zero_lt_one⟩) = v := by
      funext a
      obtain rfl : a = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim a ⟨0, Nat.zero_lt_one⟩
      exact (congrFun (subFactorTangentPushforward_singleton I Q z n n
        (v ⟨0, Nat.zero_lt_one⟩)) ⟨0, Nat.zero_lt_one⟩).trans (by simp)
    exact congrArg e hv
  right_inv e := by
    ext v
    have hv : (subFactorTangentPushforward I Q z (rankOneMultiIndex n) n v)
        ⟨0, Nat.zero_lt_one⟩ = v :=
      (congrFun (subFactorTangentPushforward_singleton I Q z n n v)
        ⟨0, Nat.zero_lt_one⟩).trans (by simp only [↓reduceDIte]; rfl)
    exact congrArg e hv

/-- Canonical identification of the rank-`1` high-resolution port fiber `P_{\{n\}, z_n}` with
`LowResPortFiber (I n) (Q n) (z n)`. -/
def rankOnePortEquiv (z : SplitPhaseSpace I Q) (n : Fin N) :
    HighResPortFiber I Q (rankOneMultiIndex n)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneMultiIndex n) z) ≃ₗ[ℝ]
      LowResPortFiber (I n) (Q n) (z n) where
  toFun ef := (rankOneCovectorEquiv I Q z n ef.1, rankOneTangentEquiv I Q z n ef.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ef :=
    ((rankOneCovectorEquiv I Q z n).symm ef.1, (rankOneTangentEquiv I Q z n).symm ef.2)
  left_inv ef :=
    Prod.ext ((rankOneCovectorEquiv I Q z n).symm_apply_apply ef.1)
      ((rankOneTangentEquiv I Q z n).symm_apply_apply ef.2)
  right_inv ef :=
    Prod.ext ((rankOneCovectorEquiv I Q z n).apply_symm_apply ef.1) rfl

/-- **Single-factor open symplectic Dirac structure `\mathscr{D}_{\omega_n}` (`eq. 971`)**:
subspace of `P_{n, z_n} \oplus P_{n, z_n}` defined by
`\omega_{n\flat}(f_n) = e_n + u_n` and `y_n = f_n`. -/
def singleFactorOpenDiracFiber (z : SplitPhaseSpace I Q) (n : Fin N) :
    Submodule ℝ (LowResPortFiber (I n) (Q n) (z n) × LowResPortFiber (I n) (Q n) (z n)) where
  carrier := { q |
    canonicalFlat (I n) (Q n) (z n) q.1.2 = q.1.1 + q.2.1 ∧ q.2.2 = q.1.2 }
  zero_mem' := ⟨by simp, rfl⟩
  add_mem' {p q} hp hq :=
    ⟨((canonicalFlat (I n) (Q n) (z n)).map_add p.1.2 q.1.2).trans
        ((congrArg₂ (· + ·) hp.1 hq.1).trans (add_add_add_comm _ _ _ _)),
     congrArg₂ (· + ·) hp.2 hq.2⟩
  smul_mem' c {p} hp :=
    ⟨((canonicalFlat (I n) (Q n) (z n)).map_smul c p.1.2).trans
        ((congrArg (c • ·) hp.1).trans (smul_add _ _ _)),
     congrArg (c • ·) hp.2⟩

@[simp]
theorem mem_singleFactorOpenDiracFiber_iff (z : SplitPhaseSpace I Q) (n : Fin N)
    (q : LowResPortFiber (I n) (Q n) (z n) × LowResPortFiber (I n) (Q n) (z n)) :
    q ∈ singleFactorOpenDiracFiber I Q z n ↔
      canonicalFlat (I n) (Q n) (z n) q.1.2 = q.1.1 + q.2.1 ∧ q.2.2 = q.1.2 := by
  rfl

/-- **Isotropy of `\mathscr{D}_{\omega_n}` (`eq. 961`)**: `e_n(f_n) + u_n(y_n) = 0`. -/
theorem singleFactorOpenDirac_isotropic (z : SplitPhaseSpace I Q) (n : Fin N)
    {q : LowResPortFiber (I n) (Q n) (z n) × LowResPortFiber (I n) (Q n) (z n)}
    (hq : q ∈ singleFactorOpenDiracFiber I Q z n) :
    q.1.1 q.1.2 + q.2.1 q.2.2 = 0 := by
  obtain ⟨h1, h2⟩ := (mem_singleFactorOpenDiracFiber_iff I Q z n q).mp hq
  have he : q.1.1 = canonicalFlat (I n) (Q n) (z n) q.1.2 - q.2.1 :=
    eq_sub_of_add_eq h1.symm
  rw [he, h2, sub_apply, sub_add_cancel,
    canonicalFlat_def, SmoothTwoForm.flat_apply, ← SmoothForm.bilinFormAt_apply]
  exact SmoothForm.isAlt_bilinFormAt (canonicalSymplecticForm (I n) (Q n)) (z n) q.1.2

/-- **Half-rank isomorphism for `\mathscr{D}_{\omega_n}` (`eq. 978`)**:
`(e_n, u_n) \mapsto`
`((e_n, \omega_{n\flat}^{-1}(e_n + u_n)), (u_n, \omega_{n\flat}^{-1}(e_n + u_n)))`. -/
def singleFactorOpenDiracEffortEquiv [∀ n, FiniteDimensional ℝ (E n)]
    (z : SplitPhaseSpace I Q) (n : Fin N) :
    singleFactorOpenDiracFiber I Q z n ≃ₗ[ℝ]
      (TangentSpace (cotangentModel (I n)) (z n) →L[ℝ] ℝ) ×
        (TangentSpace (cotangentModel (I n)) (z n) →L[ℝ] ℝ) :=
  have hinv := (CotangentBundle.isSymplectic_symplecticForm
    (I := I n) (M := Q n)).isNondegenerate.isInvertible_flat (z n)
  { toFun := fun q ↦ (q.1.1.1, q.1.2.1)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun eu ↦
      let f := (canonicalFlat (I n) (Q n) (z n)).inverse (eu.1 + eu.2)
      ⟨((eu.1, f), (eu.2, f)), ⟨hinv.self_apply_inverse (eu.1 + eu.2), rfl⟩⟩
    left_inv := fun ⟨⟨p1, p2⟩, hq⟩ ↦ by
      obtain ⟨h1, h2⟩ := (mem_singleFactorOpenDiracFiber_iff I Q z n _).mp hq
      have hf : (canonicalFlat (I n) (Q n) (z n)).inverse (p1.1 + p2.1) = p1.2 := by
        calc
          (canonicalFlat (I n) (Q n) (z n)).inverse (p1.1 + p2.1) =
              (canonicalFlat (I n) (Q n) (z n)).inverse
                (canonicalFlat (I n) (Q n) (z n) p1.2) :=
            congrArg (canonicalFlat (I n) (Q n) (z n)).inverse h1.symm
          _ = p1.2 := hinv.inverse_apply_self p1.2
      apply Subtype.ext
      exact Prod.ext (Prod.ext rfl hf) (Prod.ext rfl (hf.trans h2.symm))
    right_inv := fun _ ↦ rfl }

/-- **Half-rank dimension formula for `\mathscr{D}_{\omega_n}` (`eq. 978`)**:
`\dim \mathscr{D}_{\omega_n, z_n} \cdot 2 = \dim(P_{n, z_n} \oplus P_{n, z_n})`. -/
theorem finrank_singleFactorOpenDirac_mul_two [∀ n, FiniteDimensional ℝ (E n)]
    (z : SplitPhaseSpace I Q) (n : Fin N) :
    Module.finrank ℝ (singleFactorOpenDiracFiber I Q z n) * 2 =
      Module.finrank ℝ
        (LowResPortFiber (I n) (Q n) (z n) × LowResPortFiber (I n) (Q n) (z n)) := by
  rw [(singleFactorOpenDiracEffortEquiv I Q z n).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod]
  have hdual : Module.finrank ℝ (TangentSpace (cotangentModel (I n)) (z n) →L[ℝ] ℝ) =
      Module.finrank ℝ (TangentSpace (cotangentModel (I n)) (z n)) := by
    rw [LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := TangentSpace (cotangentModel (I n)) (z n)) (F' := ℝ)).symm,
      Subspace.dual_finrank_eq]
  omega

/-- **Higher-rank junction Dirac structure `\mathscr{D}_{i_1\dots i_r}` (`eq. 994`)**:
for `r \ge 2`, subspace of `P_{i_1\dots i_r} \oplus P_{i_1\dots i_r}` defined by
`f_{i_1\dots i_r} = y_{i_1\dots i_r}` and `u_{i_1\dots i_r} = -e_{i_1\dots i_r}`. -/
def higherRankJunctionDiracFiber {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) :
    Submodule ℝ (HighResPortFiber I Q i w × HighResPortFiber I Q i w) where
  carrier := { q | q.1.2 = q.2.2 ∧ q.2.1 = -q.1.1 }
  zero_mem' := ⟨rfl, neg_zero.symm⟩
  add_mem' {p q} hp hq := ⟨congrArg₂ (· + ·) hp.1 hq.1, by
    ext v
    calc
      (p.2.1 + q.2.1) v = p.2.1 v + q.2.1 v := rfl
      _ = (-p.1.1) v + (-q.1.1) v := congrArg₂ (· + ·) (congrArg (· v) hp.2) (congrArg (· v) hq.2)
      _ = -(p.1.1 v + q.1.1 v) := (neg_add _ _).symm
      _ = -(p.1.1 + q.1.1) v := rfl⟩
  smul_mem' c {p} hp := ⟨congrArg (c • ·) hp.1, by
    ext v
    calc
      (c • p.2.1) v = c * p.2.1 v := rfl
      _ = c * (-p.1.1) v := congrArg (c * ·) (congrArg (· v) hp.2)
      _ = -(c * p.1.1 v) := mul_neg c (p.1.1 v)
      _ = -(c • p.1.1) v := rfl⟩

@[simp]
theorem mem_higherRankJunctionDiracFiber_iff {r : ℕ} (i : MultiIndex N r)
    (w : SubPhaseSpace I Q i) (q : HighResPortFiber I Q i w × HighResPortFiber I Q i w) :
    q ∈ higherRankJunctionDiracFiber I Q i w ↔ q.1.2 = q.2.2 ∧ q.2.1 = -q.1.1 := by
  rfl

/-- **Isotropy of `\mathscr{D}_{i_1\dots i_r}` (`eq. 991`)**:
`e_{i_1\dots i_r}(f_{i_1\dots i_r}) + u_{i_1\dots i_r}(y_{i_1\dots i_r}) = 0`. -/
theorem higherRankJunctionDirac_isotropic {r : ℕ} (i : MultiIndex N r)
    (w : SubPhaseSpace I Q i) {q : HighResPortFiber I Q i w × HighResPortFiber I Q i w}
    (hq : q ∈ higherRankJunctionDiracFiber I Q i w) :
    q.1.1 q.1.2 + q.2.1 q.2.2 = 0 := by
  obtain ⟨h1, h2⟩ := (mem_higherRankJunctionDiracFiber_iff I Q i w q).mp hq
  calc
    q.1.1 q.1.2 + q.2.1 q.2.2 = q.1.1 q.2.2 + (-q.1.1) q.2.2 :=
      congrArg₂ (· + ·) (congrArg q.1.1 h1) (congrArg (fun f ↦ f q.2.2) h2)
    _ = 0 := add_neg_cancel _

/-- **Half-rank isomorphism for `\mathscr{D}_{i_1\dots i_r}`**:
`(e_{i_1\dots i_r}, f_{i_1\dots i_r}) \mapsto`
`((e_{i_1\dots i_r}, f_{i_1\dots i_r}), (-e_{i_1\dots i_r}, f_{i_1\dots i_r}))`. -/
def higherRankJunctionDiracEquiv {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) :
    higherRankJunctionDiracFiber I Q i w ≃ₗ[ℝ] HighResPortFiber I Q i w where
  toFun q := q.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨(p, (-p.1, p.2)), ⟨rfl, rfl⟩⟩
  left_inv := fun ⟨⟨p1, p2⟩, hq⟩ ↦ by
    obtain ⟨h1, h2⟩ := (mem_higherRankJunctionDiracFiber_iff I Q i w (p1, p2)).mp hq
    apply Subtype.ext
    have hp2 : (-p1.1, p1.2) = p2 := Prod.ext h2.symm h1
    exact Prod.ext rfl hp2
  right_inv _ := rfl

/-- **Half-rank dimension formula for `\mathscr{D}_{i_1\dots i_r}`**:
`\dim \mathscr{D}_{i_1\dots i_r, w} \cdot 2 =`
`\dim(P_{i_1\dots i_r, w} \oplus P_{i_1\dots i_r, w})`. -/
theorem finrank_higherRankJunctionDirac_mul_two [∀ n, FiniteDimensional ℝ (E n)]
    {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) :
    Module.finrank ℝ (higherRankJunctionDiracFiber I Q i w) * 2 =
      Module.finrank ℝ (HighResPortFiber I Q i w × HighResPortFiber I Q i w) := by
  have : Module.Finite ℝ (HighResPortFiber I Q i w) := Module.Finite.prod
  rw [(higherRankJunctionDiracEquiv I Q i w).finrank_eq]
  have hprod : Module.finrank ℝ (HighResPortFiber I Q i w × HighResPortFiber I Q i w) =
      Module.finrank ℝ (HighResPortFiber I Q i w) +
        Module.finrank ℝ (HighResPortFiber I Q i w) :=
    Module.finrank_prod
  omega

/-- Defining predicate for membership in the repaired topological interconnection Dirac
structure `\mathscr{D}_{\mathrm{int}}` (`eq. 1003`). -/
def interconnectionDiracPred (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) : Prop :=
  (∀ n : Fin N,
    -(rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) =
      ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
        subFactorCovectorPullback I Q z α.2 n (p α).1) ∧
  (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
    (p α).2 = ∑ n : Fin N,
      subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n))

/-- The zero port element satisfies `interconnectionDiracPred`. -/
theorem interconnectionDirac_zero_mem (z : SplitPhaseSpace I Q) :
    interconnectionDiracPred I Q z 0 := by
  let p0 : TotalHighResPortFiber I Q z := fun _ ↦ (0, 0)
  change (∀ n : Fin N,
    -(rankOneCovectorEquiv I Q z n (0 : _ →L[ℝ] ℝ)) =
      ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
        subFactorCovectorPullback I Q z α.2 n 0) ∧
    (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
      (0 : TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) α.2 z)) =
        ∑ n : Fin N,
          subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p0 n))
  refine ⟨fun n ↦ ?_, fun α _ ↦ ?_⟩
  · rw [(rankOneCovectorEquiv I Q z n).map_zero, neg_zero]
    refine (Finset.sum_eq_zero fun α _ ↦ ?_).symm
    ext v
    rfl
  · refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
    have hflow0 : singleFactorFlow I Q p0 n = 0 := rfl
    calc
      subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p0 n) =
          subFactorTangentPushforward I Q z α.2 n 0 :=
        congrArg (subFactorTangentPushforward I Q z α.2 n) hflow0
      _ = 0 :=
        (mfderiv (cotangentModel (I n)) (subPhaseModel I α.2)
          (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) α.2 ∘
            pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n)).map_zero

/-- Closure of `interconnectionDiracPred` under addition. -/
theorem interconnectionDirac_add_mem (z : SplitPhaseSpace I Q)
    {p q : TotalHighResPortFiber I Q z}
    (hp : interconnectionDiracPred I Q z p) (hq : interconnectionDiracPred I Q z q) :
    interconnectionDiracPred I Q z (p + q) := by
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
      _ = (∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            subFactorCovectorPullback I Q z α.2 n (p α).1) +
          ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            subFactorCovectorPullback I Q z α.2 n (q α).1 :=
          congrArg₂ (· + ·) (hp.1 n) (hq.1 n)
      _ = ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            (subFactorCovectorPullback I Q z α.2 n (p α).1 +
              subFactorCovectorPullback I Q z α.2 n (q α).1) :=
          Finset.sum_add_distrib.symm
      _ = ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            subFactorCovectorPullback I Q z α.2 n ((p + q) α).1 := by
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

/-- Closure of `interconnectionDiracPred` under scalar multiplication. -/
theorem interconnectionDirac_smul_mem (z : SplitPhaseSpace I Q)
    (c : ℝ) {p : TotalHighResPortFiber I Q z}
    (hp : interconnectionDiracPred I Q z p) :
    interconnectionDiracPred I Q z (c • p) := by
  refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
  · calc
      -(rankOneCovectorEquiv I Q z n ((c • p) (rankOneTotalIndex n)).1) =
          -(rankOneCovectorEquiv I Q z n (c • (p (rankOneTotalIndex n)).1)) := rfl
      _ = -(c • rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) :=
          congrArg Neg.neg ((rankOneCovectorEquiv I Q z n).map_smul c _)
      _ = c • -(rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) :=
          (smul_neg c _).symm
      _ = c • ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            subFactorCovectorPullback I Q z α.2 n (p α).1 :=
          congrArg (c • ·) (hp.1 n)
      _ = ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            c • subFactorCovectorPullback I Q z α.2 n (p α).1 :=
          Finset.smul_sum
      _ = ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            subFactorCovectorPullback I Q z α.2 n ((c • p) α).1 := by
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

/-- **Pure topological interconnection Dirac structure `\mathscr{D}_{\mathrm{int}}` (`eq. 1003`,
repaired)**:
subspace of the total port space `P_{N, z}` defined by:
1. `-v_n = \sum_{\alpha \in \bigcup_{r=2}^N \mathcal{I}(r)} `
   `(s^{T^*Q}_\alpha \circ m^{T^*Q}_n(\overline{z}))^* v_\alpha` for `n \in \{1, \dots, N\}`, and
2. `z_\alpha = \sum_{n=1}^N (s^{T^*Q}_\alpha \circ m^{T^*Q}_n(\overline{z}))_* z_n`
   for all `\alpha \in \bigcup_{r=2}^N \mathcal{I}(r)`. -/
def interconnectionDiracFiber (z : SplitPhaseSpace I Q) :
    Submodule ℝ (TotalHighResPortFiber I Q z) where
  carrier := { p | interconnectionDiracPred I Q z p }
  zero_mem' := interconnectionDirac_zero_mem I Q z
  add_mem' := interconnectionDirac_add_mem I Q z
  smul_mem' := interconnectionDirac_smul_mem I Q z

@[simp]
theorem mem_interconnectionDiracFiber_iff (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) :
    p ∈ interconnectionDiracFiber I Q z ↔
      (∀ n : Fin N,
        -(rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1) =
          ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            subFactorCovectorPullback I Q z α.2 n (p α).1) ∧
      (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
        (p α).2 = ∑ n : Fin N,
          subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n)) := by
  rfl

/-- Every multi-index in `\mathcal{I}` whose rank is not at least `2` equals the canonical
rank-`1` singleton `(1, (n_0))`. -/
theorem eq_rankOneTotalIndex_of_not_two_le {N : ℕ}
    (α : TotalMultiIndex N) (hα : ¬ 2 ≤ α.1.1) :
    α = rankOneTotalIndex (α.2.1 ⟨0, by have := α.1.2.1; omega⟩) := by
  have hr1 : α.1.1 = 1 := by
    have hge1 := α.1.2.1
    omega
  rcases α with ⟨⟨r, hr1', hrN⟩, i⟩
  dsimp only at hr1
  subst hr1
  ext
  · rfl
  · apply heq_of_eq
    ext a
    obtain rfl : a = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim a ⟨0, Nat.zero_lt_one⟩
    rfl

/-- Splitting a sum over `\mathcal{I} = \bigcup_{r=1}^N \mathcal{I}(r)` into rank-`1` singletons
and higher-rank (`r \ge 2`) multi-indices. -/
theorem sum_totalMultiIndex_split_rank_one {M : Type*} [AddCommMonoid M]
    (f : TotalMultiIndex N → M) :
    (∑ α : TotalMultiIndex N, f α) =
      (∑ n : Fin N, f (rankOneTotalIndex n)) +
        ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1), f α := by
  have hpart : (∑ α : TotalMultiIndex N, f α) =
      (∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ α.1.1 = 1), f α) +
        ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ ¬ α.1.1 = 1), f α :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  rw [hpart]
  congr 1
  · symm
    refine Finset.sum_bij (fun (n : Fin N) _ ↦ rankOneTotalIndex n) ?_ ?_ ?_ ?_
    · intro n _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro n₁ _ n₂ _ heq
      exact congrArg (fun α : TotalMultiIndex N ↦ α.2.1 ⟨0, by have := α.1.2.1; omega⟩) heq
    · intro α hα
      have hr1 : α.1.1 = 1 := (Finset.mem_filter.mp hα).2
      refine ⟨α.2.1 ⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      exact (eq_rankOneTotalIndex_of_not_two_le α (by omega)).symm
    · intro _ _
      rfl
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hge1 := α.1.2.1
    omega

/-- **Isotropy (power balance) of `\mathscr{D}_{\mathrm{int}}`**:
`\sum_{\alpha \in \mathcal{I}} v_\alpha(z_\alpha) = 0` for every
`\bigolist (v_\alpha, z_\alpha) \in \mathscr{D}_{\mathrm{int}, z}`. -/
theorem interconnectionDirac_isotropic (z : SplitPhaseSpace I Q)
    {p : TotalHighResPortFiber I Q z} (hp : p ∈ interconnectionDiracFiber I Q z) :
    (∑ α : TotalMultiIndex N, (p α).1 (p α).2) = 0 := by
  obtain ⟨h1, h2⟩ := (mem_interconnectionDiracFiber_iff I Q z p).mp hp
  let term : TotalMultiIndex N → Fin N → ℝ := fun α n ↦
    subFactorCovectorPullback I Q z α.2 n (p α).1 (singleFactorFlow I Q p n)
  have hsingle : (∑ n : Fin N,
      (p (rankOneTotalIndex n)).1 (p (rankOneTotalIndex n)).2) =
      ∑ n : Fin N,
        rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1
          (singleFactorFlow I Q p n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hv : (p (rankOneTotalIndex n)).2 = fun _ : Fin 1 ↦ singleFactorFlow I Q p n := by
      funext a
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp a.2)
      rw [ha]
      rfl
    calc
      (p (rankOneTotalIndex n)).1 (p (rankOneTotalIndex n)).2 =
          (p (rankOneTotalIndex n)).1 (fun _ : Fin 1 ↦ singleFactorFlow I Q p n) :=
        congrArg (p (rankOneTotalIndex n)).1 hv
      _ = (p (rankOneTotalIndex n)).1
            (subFactorTangentPushforward I Q z (rankOneMultiIndex n) n
              (singleFactorFlow I Q p n)) := by
          rw [subFactorTangentPushforward_singleton]
          simp only [↓reduceDIte]
      _ = rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1
            (singleFactorFlow I Q p n) := rfl
  have hhigher :
      (∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1), (p α).1 (p α).2) =
      ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
        ∑ n : Fin N, term α n := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    calc
      (p α).1 (p α).2 =
          (p α).1
            (∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n)) :=
        congrArg (p α).1 (h2 α (Finset.mem_filter.mp hα).2)
      _ = ∑ n : Fin N, term α n :=
        map_sum (p α).1 _ Finset.univ
  calc
    (∑ α : TotalMultiIndex N, (p α).1 (p α).2) =
        (∑ n : Fin N, (p (rankOneTotalIndex n)).1 (p (rankOneTotalIndex n)).2) +
          ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1), (p α).1 (p α).2 :=
      sum_totalMultiIndex_split_rank_one _
    _ = (∑ n : Fin N,
          rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1
            (singleFactorFlow I Q p n)) +
        ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
          ∑ n : Fin N, term α n :=
      congrArg₂ (· + ·) hsingle hhigher
    _ = (∑ n : Fin N,
          rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1
            (singleFactorFlow I Q p n)) +
        ∑ n : Fin N,
          ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1), term α n :=
      congrArg (_ + ·) Finset.sum_comm
    _ = ∑ n : Fin N,
          (rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1
              (singleFactorFlow I Q p n) +
            ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1), term α n) :=
      Finset.sum_add_distrib.symm
    _ = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hsum_cov :
          (∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1), term α n) =
          (∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ 2 ≤ α.1.1),
            subFactorCovectorPullback I Q z α.2 n (p α).1) (singleFactorFlow I Q p n) :=
        (sum_apply _ _ _).symm
      rw [hsum_cov, ← h1 n, neg_apply, add_neg_cancel]

private lemma not_two_le_rankOne {N : ℕ} (n : Fin N) : ¬ 2 ≤ (rankOneTotalIndex n).1.1 := by
  change ¬ 2 ≤ 1
  decide

/-- Explicit right/left inverse map reconstructing a total high-resolution port element from
higher-rank effort covectors and single-factor flow vectors (`eq. 1017`). -/
def interconnectionDiracInv (z : SplitPhaseSpace I Q)
    (vf :
      ((α : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) →
        TangentSpace (subPhaseModel I α.1.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.1.2 z) →L[ℝ] ℝ) ×
      (∀ n : Fin N, TangentSpace (cotangentModel (I n)) (z n))) :
    TotalHighResPortFiber I Q z :=
  fun α ↦
    if hα : 2 ≤ α.1.1 then
      (vf.1 ⟨α, hα⟩, ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (vf.2 n))
    else
      let k0 : Fin α.1.1 := ⟨0, by have := α.1.2.1; omega⟩
      let n0 : Fin N := α.2.1 k0
      ((-(∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback I Q z β.2 n0
              (if hβ : 2 ≤ β.1.1 then vf.1 ⟨β, hβ⟩ else 0))).comp
          (ContinuousLinearMap.proj k0),
       subFactorTangentPushforward I Q z α.2 n0 (vf.2 n0))

lemma interconnectionDiracInv_of_two_le (z : SplitPhaseSpace I Q)
    (vf :
      ((α : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) →
        TangentSpace (subPhaseModel I α.1.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.1.2 z) →L[ℝ] ℝ) ×
      (∀ n : Fin N, TangentSpace (cotangentModel (I n)) (z n)))
    (α : TotalMultiIndex N) (hα : 2 ≤ α.1.1) :
    interconnectionDiracInv I Q z vf α =
      (vf.1 ⟨α, hα⟩, ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (vf.2 n)) := by
  dsimp only [interconnectionDiracInv]
  exact dite_eq_left hα

lemma interconnectionDiracInv_rankOne (z : SplitPhaseSpace I Q)
    (vf :
      ((α : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) →
        TangentSpace (subPhaseModel I α.1.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.1.2 z) →L[ℝ] ℝ) ×
      (∀ n : Fin N, TangentSpace (cotangentModel (I n)) (z n)))
    (n : Fin N) :
    interconnectionDiracInv I Q z vf (rankOneTotalIndex n) =
      ((rankOneCovectorEquiv I Q z n).symm
          (-(∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
              subFactorCovectorPullback I Q z β.2 n
                (if hβ : 2 ≤ β.1.1 then vf.1 ⟨β, hβ⟩ else 0))),
       subFactorTangentPushforward I Q z (rankOneMultiIndex n) n (vf.2 n)) := by
  dsimp only [interconnectionDiracInv]
  exact dite_eq_right (not_two_le_rankOne n)

lemma interconnectionDiracInv_singleFactorFlow (z : SplitPhaseSpace I Q)
    (vf :
      ((α : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) →
        TangentSpace (subPhaseModel I α.1.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.1.2 z) →L[ℝ] ℝ) ×
      (∀ n : Fin N, TangentSpace (cotangentModel (I n)) (z n)))
    (n : Fin N) :
    singleFactorFlow I Q (interconnectionDiracInv I Q z vf) n = vf.2 n := by
  have hsnd : (interconnectionDiracInv I Q z vf (rankOneTotalIndex n)).2 =
      subFactorTangentPushforward I Q z (rankOneMultiIndex n) n (vf.2 n) :=
    congrArg Prod.snd (interconnectionDiracInv_rankOne I Q z vf n)
  have h0 : (subFactorTangentPushforward I Q z (rankOneMultiIndex n) n (vf.2 n))
      ⟨0, Nat.zero_lt_one⟩ = vf.2 n :=
    (congrFun (subFactorTangentPushforward_singleton I Q z n n (vf.2 n))
      ⟨0, Nat.zero_lt_one⟩).trans (by simp only [↓reduceDIte]; rfl)
  exact (congrFun hsnd ⟨0, Nat.zero_lt_one⟩).trans h0

theorem interconnectionDiracInv_mem (z : SplitPhaseSpace I Q)
    (vf :
      ((α : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) →
        TangentSpace (subPhaseModel I α.1.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.1.2 z) →L[ℝ] ℝ) ×
      (∀ n : Fin N, TangentSpace (cotangentModel (I n)) (z n))) :
    interconnectionDiracInv I Q z vf ∈ interconnectionDiracFiber I Q z := by
  refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
  · calc
      -(rankOneCovectorEquiv I Q z n (interconnectionDiracInv I Q z vf (rankOneTotalIndex n)).1) =
          -(rankOneCovectorEquiv I Q z n
            ((rankOneCovectorEquiv I Q z n).symm
              (-(∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                  subFactorCovectorPullback I Q z β.2 n
                    (if hβ : 2 ≤ β.1.1 then vf.1 ⟨β, hβ⟩ else 0))))) :=
        congrArg Neg.neg (congrArg (rankOneCovectorEquiv I Q z n)
          (congrArg Prod.fst (interconnectionDiracInv_rankOne I Q z vf n)))
      _ = ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback I Q z β.2 n
              (if hβ : 2 ≤ β.1.1 then vf.1 ⟨β, hβ⟩ else 0) := by
          rw [(rankOneCovectorEquiv I Q z n).apply_symm_apply, neg_neg]
      _ = ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback I Q z β.2 n (interconnectionDiracInv I Q z vf β).1 := by
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          have hβ2 : 2 ≤ β.1.1 := (Finset.mem_filter.mp hβ).2
          have hβ_fst : (if hβ : 2 ≤ β.1.1 then vf.1 ⟨β, hβ⟩ else 0) =
              (interconnectionDiracInv I Q z vf β).1 :=
            (dite_eq_left hβ2).trans
              (congrArg Prod.fst (interconnectionDiracInv_of_two_le I Q z vf β hβ2)).symm
          exact congrArg (subFactorCovectorPullback I Q z β.2 n) hβ_fst
  · calc
      (interconnectionDiracInv I Q z vf α).2 =
          ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (vf.2 n) :=
        congrArg Prod.snd (interconnectionDiracInv_of_two_le I Q z vf α hα)
      _ = ∑ n : Fin N,
            subFactorTangentPushforward I Q z α.2 n
              (singleFactorFlow I Q (interconnectionDiracInv I Q z vf) n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact congrArg (subFactorTangentPushforward I Q z α.2 n)
            (interconnectionDiracInv_singleFactorFlow I Q z vf n).symm

lemma interconnectionDiracInv_left_inv_rankOne (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) (hp : interconnectionDiracPred I Q z p)
    (n0 : Fin N) :
    interconnectionDiracInv I Q z
      (fun α : { α : TotalMultiIndex N // 2 ≤ α.1.1 } ↦ (p α.1).1,
       fun n ↦ singleFactorFlow I Q p n) (rankOneTotalIndex n0) =
      p (rankOneTotalIndex n0) := by
  rw [interconnectionDiracInv_rankOne]
  refine Prod.ext ?_ ?_
  · have hsum_inner :
        (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
          subFactorCovectorPullback I Q z β.2 n0
            (if hβ : 2 ≤ β.1.1 then (p β).1 else 0)) =
        -(rankOneCovectorEquiv I Q z n0 (p (rankOneTotalIndex n0)).1) := by
      have hcongr :
          (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback I Q z β.2 n0
              (if hβ : 2 ≤ β.1.1 then (p β).1 else 0)) =
          ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback I Q z β.2 n0 (p β).1 := by
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        rw [dite_eq_left (Finset.mem_filter.mp hβ).2]
      exact hcongr.trans (hp.1 n0).symm
    have hneg :
        -(∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
          subFactorCovectorPullback I Q z β.2 n0
            (if hβ : 2 ≤ β.1.1 then (p β).1 else 0)) =
        rankOneCovectorEquiv I Q z n0 (p (rankOneTotalIndex n0)).1 :=
      (congrArg Neg.neg hsum_inner).trans (neg_neg _)
    exact (congrArg (rankOneCovectorEquiv I Q z n0).symm hneg).trans
      ((rankOneCovectorEquiv I Q z n0).symm_apply_apply (p (rankOneTotalIndex n0)).1)
  · funext a
    rcases a with ⟨_ | k, hk⟩
    · exact (congrFun (subFactorTangentPushforward_singleton I Q z n0 n0
        (singleFactorFlow I Q p n0)) ⟨0, Nat.zero_lt_one⟩).trans
        (by simp only [↓reduceDIte]; rfl)
    · exfalso
      change k + 1 < 1 at hk
      omega

lemma totalHighResPortFiber_congr_index (z : SplitPhaseSpace I Q)
    (p q : TotalHighResPortFiber I Q z) {α β : TotalMultiIndex N} (h : α = β)
    (hq : p β = q β) : p α = q α := by
  cases h
  exact hq

/-- **Half-rank isomorphism for `\mathscr{D}_{\mathrm{int}}`**:
`\mathscr{D}_{\mathrm{int}, z}` is linearly parametrized by the higher-rank efforts
`(v_\alpha)_{|\alpha| \ge 2}` and single-factor flows `(z_{\{n\}})_{n=1}^N`. -/
def interconnectionDiracHalfEquiv (z : SplitPhaseSpace I Q) :
    interconnectionDiracFiber I Q z ≃ₗ[ℝ]
      ((α : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) →
        TangentSpace (subPhaseModel I α.1.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.1.2 z) →L[ℝ] ℝ) ×
      (∀ n : Fin N, TangentSpace (cotangentModel (I n)) (z n)) where
  toFun p :=
    (fun α ↦ (p.1 α.1).1, fun n ↦ singleFactorFlow I Q p.1 n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun vf := ⟨interconnectionDiracInv I Q z vf, interconnectionDiracInv_mem I Q z vf⟩
  left_inv := fun ⟨p, hp⟩ ↦ by
    have hp' : interconnectionDiracPred I Q z p := (mem_interconnectionDiracFiber_iff I Q z p).mp hp
    apply Subtype.ext
    funext α
    dsimp only
    by_cases hα : 2 ≤ α.1.1
    · rw [interconnectionDiracInv_of_two_le I Q z _ α hα]
      exact Prod.ext rfl (hp'.2 α hα).symm
    · let n0 : Fin N := α.2.1 ⟨0, by have := α.1.2.1; omega⟩
      exact totalHighResPortFiber_congr_index I Q z _ p
        (eq_rankOneTotalIndex_of_not_two_le α hα)
        (interconnectionDiracInv_left_inv_rankOne I Q z p hp' n0)
  right_inv := fun ⟨v, f⟩ ↦ by
    refine Prod.ext (funext fun α ↦ ?_) (funext fun n ↦ ?_)
    · exact congrArg Prod.fst (interconnectionDiracInv_of_two_le I Q z (v, f) α.1 α.2)
    · exact interconnectionDiracInv_singleFactorFlow I Q z (v, f) n

/-- Equivalence splitting `TotalMultiIndex N` into higher-rank multi-indices (`|\alpha| \ge 2`)
and rank-`1` singletons `Fin N`. -/
def totalMultiIndexSumEquiv (N : ℕ) :
    { α : TotalMultiIndex N // 2 ≤ α.1.1 } ⊕ Fin N ≃ TotalMultiIndex N where
  toFun := Sum.elim Subtype.val rankOneTotalIndex
  invFun α :=
    if hα : 2 ≤ α.1.1 then
      Sum.inl ⟨α, hα⟩
    else
      Sum.inr (α.2.1 ⟨0, by have := α.1.2.1; omega⟩)
  left_inv x := by
    rcases x with ⟨α, hα⟩ | n
    · dsimp only [Sum.elim_inl]
      rw [dite_eq_left hα]
    · dsimp only [Sum.elim_inr]
      rw [dite_eq_right (not_two_le_rankOne n)]
      rfl
  right_inv α := by
    dsimp only
    by_cases hα : 2 ≤ α.1.1
    · rw [dite_eq_left hα]
      rfl
    · rw [dite_eq_right hα]
      exact (eq_rankOneTotalIndex_of_not_two_le α hα).symm

/-- Linear equivalence splitting a dependent function space over `TotalMultiIndex N`
into higher-rank (`|\alpha| \ge 2`) and rank-`1` components. -/
def piTotalMultiIndexEquiv (M : TotalMultiIndex N → Type*)
    [∀ α, AddCommMonoid (M α)] [∀ α, Module ℝ (M α)] :
    (((s : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) → M s.1) ×
      ((n : Fin N) → M (rankOneTotalIndex n))) ≃ₗ[ℝ]
      ((α : TotalMultiIndex N) → M α) :=
  let toSum :
      (((s : { α : TotalMultiIndex N // 2 ≤ α.1.1 }) → M s.1) ×
        ((n : Fin N) → M (rankOneTotalIndex n))) ≃ₗ[ℝ]
      ((x : { α : TotalMultiIndex N // 2 ≤ α.1.1 } ⊕ Fin N) →
        M (totalMultiIndexSumEquiv N x)) :=
    { toFun := fun p x ↦ Sum.casesOn x p.1 p.2
      invFun := fun f ↦ (fun s ↦ f (Sum.inl s), fun n ↦ f (Sum.inr n))
      map_add' := fun _ _ ↦ funext fun x ↦ by cases x <;> rfl
      map_smul' := fun _ _ ↦ funext fun x ↦ by cases x <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ funext fun x ↦ by cases x <;> rfl }
  toSum.trans (LinearEquiv.piCongrLeft ℝ M (totalMultiIndexSumEquiv N))

/-- Linear equivalence identifying `interconnectionDiracFiber I Q z` with
`highResDiracFiber I Q z` in finite dimensions. -/
noncomputable def interconnectionDiracEquivHighResDirac [∀ n, FiniteDimensional ℝ (E n)]
    (z : SplitPhaseSpace I Q) :
    interconnectionDiracFiber I Q z ≃ₗ[ℝ] highResDiracFiber I Q z :=
  let singleToEffort (n : Fin N) :
      TangentSpace (cotangentModel (I n)) (z n) ≃ₗ[ℝ]
        (TangentSpace (subPhaseModel I (rankOneTotalIndex n).2)
          (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) (rankOneTotalIndex n).2 z) →L[ℝ] ℝ) :=
    ((LinearEquiv.ofFinrankEq
        (TangentSpace (cotangentModel (I n)) (z n))
        (TangentSpace (cotangentModel (I n)) (z n) →ₗ[ℝ] ℝ)
        Subspace.dual_finrank_eq.symm).trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        (E := TangentSpace (cotangentModel (I n)) (z n)) (F' := ℝ))).trans
      (rankOneCovectorEquiv I Q z n).symm
  (((interconnectionDiracHalfEquiv I Q z).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _)
        (LinearEquiv.piCongrRight singleToEffort))).trans
    (piTotalMultiIndexEquiv (fun α : TotalMultiIndex N ↦
      TangentSpace (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z) →L[ℝ] ℝ))).trans
    (highResDiracEffortEquiv I Q z).symm

/-- **Half-rank dimension formula for `\mathscr{D}_{\mathrm{int}}`**:
`\dim \mathscr{D}_{\mathrm{int}, z} \cdot 2 = \dim P_{N, z}`. -/
theorem finrank_interconnectionDirac_mul_two [∀ n, FiniteDimensional ℝ (E n)]
    (z : SplitPhaseSpace I Q) :
    Module.finrank ℝ (interconnectionDiracFiber I Q z) * 2 =
      Module.finrank ℝ (TotalHighResPortFiber I Q z) := by
  rw [(interconnectionDiracEquivHighResDirac I Q z).finrank_eq,
    finrank_highResDiracFiber_mul_two I Q z]

/-- **Interconnected network of constituent Dirac structures (`eq. 1017`)**:
the set of total high-resolution port elements `((e_\alpha, f_\alpha))_{\alpha \in \mathcal{I}}`
for which there exist auxiliary port variables `((u_\alpha, y_\alpha))_{\alpha \in \mathcal{I}}`
satisfying `\mathscr{D}_{\mathrm{int}}`, `\mathscr{D}_{\omega_n}`, and `\mathscr{D}_{i_1\dots i_r}`
simultaneously. -/
def interconnectedDiracSet (z : SplitPhaseSpace I Q) :
    Set (TotalHighResPortFiber I Q z) :=
  { p | ∃ u : TotalHighResPortFiber I Q z,
    u ∈ interconnectionDiracFiber I Q z ∧
    (∀ n : Fin N,
      (rankOnePortEquiv I Q z n (p (rankOneTotalIndex n)),
       rankOnePortEquiv I Q z n (u (rankOneTotalIndex n))) ∈
        singleFactorOpenDiracFiber I Q z n) ∧
    (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
      (p α, u α) ∈ higherRankJunctionDiracFiber I Q α.2
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z)) }

/-- Rank-`1` covector pull-back sum reduces to the `n`-th singleton covector. -/
theorem sum_rank_one_subFactorCovectorPullback
    (z : SplitPhaseSpace I Q) (n : Fin N) (p : TotalHighResPortFiber I Q z) :
    (∑ m : Fin N,
      subFactorCovectorPullback I Q z (rankOneMultiIndex m) n
        (p (rankOneTotalIndex m)).1) =
      rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1 := by
  ext An
  rw [sum_apply, Finset.sum_eq_single n]
  · change (p (rankOneTotalIndex n)).1
        (subFactorTangentPushforward I Q z (rankOneMultiIndex n) n An) =
      (p (rankOneTotalIndex n)).1
        (subFactorTangentPushforward I Q z (rankOneMultiIndex n) n An)
    rfl
  · intro m _ hmn
    change (p (rankOneTotalIndex m)).1
        (subFactorTangentPushforward I Q z (rankOneMultiIndex m) n An) = 0
    rw [subFactorTangentPushforward_singleton]
    simp only [hmn, ↓reduceDIte]
    exact (p (rankOneTotalIndex m)).1.map_zero
  · intro hn
    exact absurd (Finset.mem_univ n) hn

private def interconnectionAuxWitness (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) : TotalHighResPortFiber I Q z :=
  fun α ↦
    if hα : 2 ≤ α.1.1 then
      (-(p α).1, (p α).2)
    else
      let k0 : Fin α.1.1 := ⟨0, by have := α.1.2.1; omega⟩
      let n0 : Fin N := α.2.1 k0
      ((∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
          subFactorCovectorPullback I Q z β.2 n0 (p β).1).comp
          (ContinuousLinearMap.proj k0),
       subFactorTangentPushforward I Q z α.2 n0 (singleFactorFlow I Q p n0))

private lemma interconnectionAuxWitness_of_two_le (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) (α : TotalMultiIndex N) (hα : 2 ≤ α.1.1) :
    interconnectionAuxWitness I Q z p α = (-(p α).1, (p α).2) := by
  dsimp only [interconnectionAuxWitness]
  exact dite_eq_left hα

private lemma interconnectionAuxWitness_rankOne (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) (n : Fin N) :
    interconnectionAuxWitness I Q z p (rankOneTotalIndex n) =
      ((rankOneCovectorEquiv I Q z n).symm
          (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback I Q z β.2 n (p β).1),
       subFactorTangentPushforward I Q z (rankOneMultiIndex n) n (singleFactorFlow I Q p n)) := by
  dsimp only [interconnectionAuxWitness]
  exact dite_eq_right (not_two_le_rankOne n)

private lemma interconnectionAuxWitness_singleFactorFlow (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) (n : Fin N) :
    singleFactorFlow I Q (interconnectionAuxWitness I Q z p) n = singleFactorFlow I Q p n := by
  have hsnd : (interconnectionAuxWitness I Q z p (rankOneTotalIndex n)).2 =
      subFactorTangentPushforward I Q z (rankOneMultiIndex n) n (singleFactorFlow I Q p n) :=
    congrArg Prod.snd (interconnectionAuxWitness_rankOne I Q z p n)
  have h0 : (subFactorTangentPushforward I Q z (rankOneMultiIndex n) n (singleFactorFlow I Q p n))
      ⟨0, Nat.zero_lt_one⟩ = singleFactorFlow I Q p n :=
    (congrFun (subFactorTangentPushforward_singleton I Q z n n (singleFactorFlow I Q p n))
      ⟨0, Nat.zero_lt_one⟩).trans (by simp only [↓reduceDIte]; rfl)
  exact (congrFun hsnd ⟨0, Nat.zero_lt_one⟩).trans h0

/-- **Main interconnection equivalence (`eq. 1017` = `eq. 870`)**:
the interconnected network of `\mathscr{D}_{\omega_n}`, `\mathscr{D}_{i_1\dots i_r}`, and
`\mathscr{D}_{\mathrm{int}}` reproduces the high-resolution Dirac structure `\mathscr{D}_N`. -/
theorem mem_highResDiracFiber_iff_interconnected (z : SplitPhaseSpace I Q)
    (p : TotalHighResPortFiber I Q z) :
    p ∈ highResDiracFiber I Q z ↔ p ∈ interconnectedDiracSet I Q z := by
  change highResDiracPred I Q z p ↔
    ∃ u : TotalHighResPortFiber I Q z,
      u ∈ interconnectionDiracFiber I Q z ∧
      (∀ n : Fin N,
        (rankOnePortEquiv I Q z n (p (rankOneTotalIndex n)),
         rankOnePortEquiv I Q z n (u (rankOneTotalIndex n))) ∈
          singleFactorOpenDiracFiber I Q z n) ∧
      (∀ α : TotalMultiIndex N, 2 ≤ α.1.1 →
        (p α, u α) ∈ higherRankJunctionDiracFiber I Q α.2
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨interconnectionAuxWitness I Q z p, ?_, fun n ↦ ?_, fun α hα ↦ ?_⟩
    · rw [mem_interconnectionDiracFiber_iff]
      refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
      · calc
          -(rankOneCovectorEquiv I Q z n
              (interconnectionAuxWitness I Q z p (rankOneTotalIndex n)).1) =
              -(rankOneCovectorEquiv I Q z n
                ((rankOneCovectorEquiv I Q z n).symm
                  (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                    subFactorCovectorPullback I Q z β.2 n (p β).1))) :=
            congrArg Neg.neg (congrArg (rankOneCovectorEquiv I Q z n)
              (congrArg Prod.fst (interconnectionAuxWitness_rankOne I Q z p n)))
          _ = -(∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                subFactorCovectorPullback I Q z β.2 n (p β).1) :=
              congrArg Neg.neg ((rankOneCovectorEquiv I Q z n).apply_symm_apply _)
          _ = ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                -(subFactorCovectorPullback I Q z β.2 n (p β).1) := by
              rw [Finset.sum_neg_distrib]
          _ = ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                subFactorCovectorPullback I Q z β.2 n
                  (interconnectionAuxWitness I Q z p β).1 := by
              refine Finset.sum_congr rfl fun β hβ ↦ ?_
              have hβ_eq := interconnectionAuxWitness_of_two_le I Q z p β
                (Finset.mem_filter.mp hβ).2
              have hβ_fst : (interconnectionAuxWitness I Q z p β).1 = -(p β).1 :=
                congrArg Prod.fst hβ_eq
              rw [hβ_fst]
              ext v
              rfl
      · calc
          (interconnectionAuxWitness I Q z p α).2 = (-(p α).1, (p α).2).2 :=
            congrArg Prod.snd (interconnectionAuxWitness_of_two_le I Q z p α hα)
          _ = ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) :=
            h2 α hα
          _ = ∑ n : Fin N,
                subFactorTangentPushforward I Q z α.2 n
                  (singleFactorFlow I Q (interconnectionAuxWitness I Q z p) n) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              exact congrArg (subFactorTangentPushforward I Q z α.2 n)
                (interconnectionAuxWitness_singleFactorFlow I Q z p n).symm
    · rw [mem_singleFactorOpenDiracFiber_iff]
      refine ⟨?_, ?_⟩
      · calc
          canonicalFlat (I n) (Q n) (z n)
              (rankOnePortEquiv I Q z n (p (rankOneTotalIndex n))).2 =
              canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q p n) := rfl
          _ = ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1 := h1 n
          _ = (∑ m : Fin N,
                subFactorCovectorPullback I Q z (rankOneMultiIndex m) n
                  (p (rankOneTotalIndex m)).1) +
              ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                subFactorCovectorPullback I Q z β.2 n (p β).1 :=
              sum_totalMultiIndex_split_rank_one
                (fun α : TotalMultiIndex N ↦ subFactorCovectorPullback I Q z α.2 n (p α).1)
          _ = rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1 +
              ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                subFactorCovectorPullback I Q z β.2 n (p β).1 :=
              congrArg (· + _) (sum_rank_one_subFactorCovectorPullback I Q z n p)
          _ = rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1 +
              rankOneCovectorEquiv I Q z n
                (interconnectionAuxWitness I Q z p (rankOneTotalIndex n)).1 := by
              congr 1
              calc
                (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                    subFactorCovectorPullback I Q z β.2 n (p β).1) =
                    rankOneCovectorEquiv I Q z n
                      ((rankOneCovectorEquiv I Q z n).symm
                        (∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                          subFactorCovectorPullback I Q z β.2 n (p β).1)) :=
                  ((rankOneCovectorEquiv I Q z n).apply_symm_apply _).symm
                _ = rankOneCovectorEquiv I Q z n
                      (interconnectionAuxWitness I Q z p (rankOneTotalIndex n)).1 :=
                  congrArg (rankOneCovectorEquiv I Q z n)
                    (congrArg Prod.fst (interconnectionAuxWitness_rankOne I Q z p n)).symm
      · exact interconnectionAuxWitness_singleFactorFlow I Q z p n
    · rw [mem_higherRankJunctionDiracFiber_iff,
        interconnectionAuxWitness_of_two_le I Q z p α hα]
      exact ⟨rfl, rfl⟩
  · rintro ⟨u, hu_int, hu_om, hu_junc⟩
    obtain ⟨hint1, hint2⟩ := (mem_interconnectionDiracFiber_iff I Q z u).mp hu_int
    refine ⟨fun n ↦ ?_, fun α hα ↦ ?_⟩
    · obtain ⟨hom1, _⟩ := (mem_singleFactorOpenDiracFiber_iff I Q z n _).mp (hu_om n)
      have hu_n : rankOneCovectorEquiv I Q z n (u (rankOneTotalIndex n)).1 =
          ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
            subFactorCovectorPullback I Q z β.2 n (p β).1 := by
        rw [← neg_neg (rankOneCovectorEquiv I Q z n (u (rankOneTotalIndex n)).1), hint1 n,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hj2 := ((mem_higherRankJunctionDiracFiber_iff I Q β.2 _ _).mp
          (hu_junc β (Finset.mem_filter.mp hβ).2)).2
        rw [hj2]
        ext v
        exact neg_neg ((subFactorCovectorPullback I Q z β.2 n (p β).1) v)
      calc
        canonicalFlat (I n) (Q n) (z n) (singleFactorFlow I Q p n) =
            rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1 +
              rankOneCovectorEquiv I Q z n (u (rankOneTotalIndex n)).1 := hom1
        _ = rankOneCovectorEquiv I Q z n (p (rankOneTotalIndex n)).1 +
              ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
                subFactorCovectorPullback I Q z β.2 n (p β).1 :=
            congrArg (_ + ·) hu_n
        _ = (∑ m : Fin N,
              subFactorCovectorPullback I Q z (rankOneMultiIndex m) n
                (p (rankOneTotalIndex m)).1) +
            ∑ β ∈ Finset.univ.filter (fun β : TotalMultiIndex N ↦ 2 ≤ β.1.1),
              subFactorCovectorPullback I Q z β.2 n (p β).1 :=
            congrArg (· + _) (sum_rank_one_subFactorCovectorPullback I Q z n p).symm
        _ = ∑ α : TotalMultiIndex N, subFactorCovectorPullback I Q z α.2 n (p α).1 :=
            (sum_totalMultiIndex_split_rank_one
              (fun α : TotalMultiIndex N ↦ subFactorCovectorPullback I Q z α.2 n (p α).1)).symm
    · obtain ⟨hj1, _⟩ := (mem_higherRankJunctionDiracFiber_iff I Q α.2 _ _).mp (hu_junc α hα)
      have hflow : ∀ n : Fin N, singleFactorFlow I Q u n = singleFactorFlow I Q p n :=
        fun n ↦ ((mem_singleFactorOpenDiracFiber_iff I Q z n _).mp (hu_om n)).2
      calc
        (p α).2 = (u α).2 := hj1
        _ = ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q u n) :=
          hint2 α hα
        _ = ∑ n : Fin N, subFactorTangentPushforward I Q z α.2 n (singleFactorFlow I Q p n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact congrArg (subFactorTangentPushforward I Q z α.2 n) (hflow n)

end Refinement

end Papers.arxiv_2607_20740
