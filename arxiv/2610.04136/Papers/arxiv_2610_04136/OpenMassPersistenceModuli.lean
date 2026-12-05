module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.OpenMassPersistence
public import Papers.arxiv_2610_04136.NonCollapsedModuli
public import PaperLib.Topology.Dimension.LocalDimension

import Papers.arxiv_2610_04136.EvenPowerDesign
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Maps.OpenQuotient
import PaperLib.Topology.Maps.Proper
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Topological One-Dimensionality of the Local Persistence Moduli Space

Formalizes the local similarity-moduli topological dimension assertion of Theorem 1.11
(`\label{thm:open-mass-persistence}` and Subsection `\label{subsec:mass-ift-completion}`) in
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski):

For every mass vector $m$ in the open neighborhood $\mathcal{U}$ of $(1,\ldots,1) \in
\mathbb{R}_{>0}^{2(k+1)}$, after imposing the rotation gauge $\theta_0 = \theta_0^0$ and quotienting
by $O(2)$ similarities and the finite mass-preserving group $\mathrm{Aut}(m)$:

1. Around the gauged solution $z_m(\phi_0)$ there are a finite stabilizer group $H_m$, a compact
   $H_m$-invariant neighborhood $K_{\mathrm{dom}}$ and open $H_m$-invariant neighborhood
   $W_{\mathrm{dom}}$ in the weighted-design slice, and an open configuration neighborhood
   $W_{m,\mathrm{cfg}} \subseteq W_{\mathrm{cfg}}$ containing both $X_{\phi_0}^{(k)}$ and
   $z_m(\phi_0)$ whose weighted spherical $k$-designs are all collision-free, strictly convex,
   and central configurations for $\sigma = 2k$.
2. On $K_{\mathrm{dom}}$, similarity equivalence inside `nonCollapsedWeightedModuli` coincides
   strictly with $H_m$-orbits, giving compact closed $M_K$ and open $M_W \subseteq M_K$ with
   $M_W$ equal to the similarity moduli image of all weighted $k$-designs for $m$ in
   $W_{m,\mathrm{cfg}}$.
3. Both $M_K$ and $M_W$ have exact Lebesgue covering dimension `coveringDim = 1` and Dowker local
   covering dimension `localCoveringDim = 1`, and $M_W$ is infinite.

## Main declarations

* `Papers.arxiv_2610_04136.openMassPersistence_moduli_dimension`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{thm:open-mass-persistence}`,
  `\label{eq:mass-persistence-rotation-gauge}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric Set Finset Filter Topology TopologicalSpace
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology ContDiff Papers.arxiv_2610_04136

/-! ### 1. Finite symmetry group action on the rotation-gauged circle slice -/

section GaugeSliceSymmetry

private abbrev MassPerm (N : ℕ) (m : Fin N → ℝ) : Type :=
  {π : Equiv.Perm (Fin N) // ∀ i : Fin N, m (π i) = m i}

private abbrev SymGroup (N : ℕ) (m : Fin N → ℝ) : Type := Bool × MassPerm N m

private def symOne {N : ℕ} (m : Fin N → ℝ) : SymGroup N m := (true, ⟨1, fun _ ↦ rfl⟩)

private def symMul {N : ℕ} {m : Fin N → ℝ} (g₁ g₂ : SymGroup N m) : SymGroup N m :=
  (g₁.1 == g₂.1, ⟨g₂.2.1 * g₁.2.1, fun i ↦ (g₂.2.2 _).trans (g₁.2.2 i)⟩)

private def symInv {N : ℕ} {m : Fin N → ℝ} (g : SymGroup N m) : SymGroup N m :=
  (g.1, ⟨g.2.1⁻¹, fun i ↦ by
    have h := g.2.2 (g.2.1⁻¹ i)
    have heq : g.2.1 (g.2.1⁻¹ i) = i := by change (g.2.1 * g.2.1⁻¹) i = i; simp
    rw [heq] at h
    exact h.symm⟩)

private lemma symMul_inv_left {N : ℕ} {m : Fin N → ℝ} (g : SymGroup N m) :
    symMul (symInv g) g = symOne m := by
  rcases g with ⟨b, ⟨π, hm⟩⟩
  apply Prod.ext
  · cases b <;> rfl
  · apply Subtype.ext; ext i; simp [symMul, symInv, symOne]

private lemma symMul_inv_right {N : ℕ} {m : Fin N → ℝ} (g : SymGroup N m) :
    symMul g (symInv g) = symOne m := by
  rcases g with ⟨b, ⟨π, hm⟩⟩
  apply Prod.ext
  · cases b <;> rfl
  · apply Subtype.ext; ext i; simp [symMul, symInv, symOne]

private def conjIf (b : Bool) (z : ℂ) : ℂ := if b then z else star z

private lemma conjIf_mul (b : Bool) (x y : ℂ) : conjIf b (x * y) = conjIf b x * conjIf b y := by
  cases b <;> simp [conjIf]

private lemma conjIf_norm (b : Bool) (z : ℂ) : ‖conjIf b z‖ = ‖z‖ := by
  cases b <;> simp [conjIf]

private lemma conjIf_comp (b₁ b₂ : Bool) (z : ℂ) :
    conjIf b₁ (conjIf b₂ z) = conjIf (b₁ == b₂) z := by
  cases b₁ <;> cases b₂ <;> simp [conjIf]

private lemma continuous_conjIf (b : Bool) : Continuous (conjIf b) := by
  cases b
  · change Continuous (fun z : ℂ ↦ star z); exact continuous_star
  · change Continuous (fun z : ℂ ↦ z); exact continuous_id

private abbrev GaugeSlice (k : ℕ) (c₀ : ℂ) : Type :=
  {w : Fin (2 * (k + 1)) → ℂ // (∀ j, ‖w j‖ = 1) ∧ w ⟨0, by omega⟩ = c₀}

private def symActFun {k : ℕ} (c₀ : ℂ) {m : Fin (2 * (k + 1)) → ℝ}
    (g : SymGroup (2 * (k + 1)) m) (w : Fin (2 * (k + 1)) → ℂ)
    (j : Fin (2 * (k + 1))) : ℂ :=
  c₀ * (conjIf g.1 (w (g.2.1 ⟨0, by omega⟩)))⁻¹ * conjIf g.1 (w (g.2.1 j))

private lemma symActFun_norm {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} (g : SymGroup (2 * (k + 1)) m)
    {w : Fin (2 * (k + 1)) → ℂ} (hw : ∀ j, ‖w j‖ = 1) (j : Fin (2 * (k + 1))) :
    ‖symActFun c₀ g w j‖ = 1 := by
  dsimp only [symActFun]
  rw [norm_mul, norm_mul, hc₀, one_mul, norm_inv, conjIf_norm, conjIf_norm, hw, hw, inv_one,
    mul_one]

private lemma symActFun_zero {k : ℕ} (c₀ : ℂ) {m : Fin (2 * (k + 1)) → ℝ}
    (g : SymGroup (2 * (k + 1)) m) {w : Fin (2 * (k + 1)) → ℂ} (hw : ∀ j, ‖w j‖ = 1) :
    symActFun c₀ g w ⟨0, by omega⟩ = c₀ := by
  have hne : conjIf g.1 (w (g.2.1 ⟨0, by omega⟩)) ≠ 0 := by
    rw [← norm_ne_zero_iff, conjIf_norm, hw]; exact one_ne_zero
  dsimp only [symActFun]
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

private lemma symActFun_one {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} {w : Fin (2 * (k + 1)) → ℂ}
    (hw0 : w ⟨0, by omega⟩ = c₀) :
    symActFun c₀ (symOne m) w = w := by
  have hc_ne : c₀ ≠ 0 := by rw [← norm_ne_zero_iff, hc₀]; exact one_ne_zero
  ext j
  dsimp only [symActFun, symOne, conjIf]
  change c₀ * (w ((1 : Equiv.Perm (Fin (2 * (k + 1)))) ⟨0, by omega⟩))⁻¹ *
      w ((1 : Equiv.Perm (Fin (2 * (k + 1)))) j) = w j
  simp only [Equiv.Perm.coe_one, id_eq, hw0, mul_inv_cancel₀ hc_ne, one_mul]

private lemma symActFun_mul {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} (g₁ g₂ : SymGroup (2 * (k + 1)) m)
    {w : Fin (2 * (k + 1)) → ℂ} (hw : ∀ j, ‖w j‖ = 1) :
    symActFun c₀ g₁ (symActFun c₀ g₂ w) = symActFun c₀ (symMul g₁ g₂) w := by
  ext j
  let u₂ : ℂ := c₀ * (conjIf g₂.1 (w (g₂.2.1 ⟨0, by omega⟩)))⁻¹
  have hu₂_norm : ‖u₂‖ = 1 := by
    dsimp only [u₂]
    rw [norm_mul, hc₀, one_mul, norm_inv, conjIf_norm, hw, inv_one]
  have hcu₂_ne : conjIf g₁.1 u₂ ≠ 0 := by
    rw [← norm_ne_zero_iff, conjIf_norm, hu₂_norm]; exact one_ne_zero
  dsimp only [symActFun]
  change c₀ * (conjIf g₁.1 (u₂ * conjIf g₂.1 (w (g₂.2.1 (g₁.2.1 ⟨0, by omega⟩)))))⁻¹ *
      conjIf g₁.1 (u₂ * conjIf g₂.1 (w (g₂.2.1 (g₁.2.1 j)))) =
    c₀ * (conjIf (g₁.1 == g₂.1) (w ((g₂.2.1 * g₁.2.1) ⟨0, by omega⟩)))⁻¹ *
      conjIf (g₁.1 == g₂.1) (w ((g₂.2.1 * g₁.2.1) j))
  rw [conjIf_mul g₁.1 u₂ _, conjIf_mul g₁.1 u₂ _, conjIf_comp, conjIf_comp, mul_inv]
  have hperm : ∀ i, (g₂.2.1 * g₁.2.1) i = g₂.2.1 (g₁.2.1 i) := fun _ ↦ rfl
  rw [hperm ⟨0, by omega⟩, hperm j]
  calc c₀ * ((conjIf g₁.1 u₂)⁻¹ *
        (conjIf (g₁.1 == g₂.1) (w (g₂.2.1 (g₁.2.1 ⟨0, by omega⟩))))⁻¹) *
        (conjIf g₁.1 u₂ * conjIf (g₁.1 == g₂.1) (w (g₂.2.1 (g₁.2.1 j))))
    _ = c₀ * (conjIf (g₁.1 == g₂.1) (w (g₂.2.1 (g₁.2.1 ⟨0, by omega⟩))))⁻¹ *
        ((conjIf g₁.1 u₂)⁻¹ * conjIf g₁.1 u₂) *
        conjIf (g₁.1 == g₂.1) (w (g₂.2.1 (g₁.2.1 j))) := by ring
    _ = c₀ * (conjIf (g₁.1 == g₂.1) (w (g₂.2.1 (g₁.2.1 ⟨0, by omega⟩))))⁻¹ *
        conjIf (g₁.1 == g₂.1) (w (g₂.2.1 (g₁.2.1 j))) := by
      rw [inv_mul_cancel₀ hcu₂_ne, mul_one]

private def symActHomeomorph {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} (g : SymGroup (2 * (k + 1)) m) :
    GaugeSlice k c₀ ≃ₜ GaugeSlice k c₀ where
  toFun w := ⟨symActFun c₀ g w.1, fun j ↦ symActFun_norm hc₀ g w.2.1 j,
    symActFun_zero c₀ g w.2.1⟩
  invFun w := ⟨symActFun c₀ (symInv g) w.1, fun j ↦ symActFun_norm hc₀ (symInv g) w.2.1 j,
    symActFun_zero c₀ (symInv g) w.2.1⟩
  left_inv w := Subtype.ext (by
    change symActFun c₀ (symInv g) (symActFun c₀ g w.1) = w.1
    rw [symActFun_mul hc₀ (symInv g) g w.2.1, symMul_inv_left, symActFun_one hc₀ w.2.2])
  right_inv w := Subtype.ext (by
    change symActFun c₀ g (symActFun c₀ (symInv g) w.1) = w.1
    rw [symActFun_mul hc₀ g (symInv g) w.2.1, symMul_inv_right, symActFun_one hc₀ w.2.2])
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    have h0_ne : ∀ w : GaugeSlice k c₀, conjIf g.1 (w.1 (g.2.1 ⟨0, by omega⟩)) ≠ 0 := fun w ↦ by
      rw [← norm_ne_zero_iff, conjIf_norm, w.2.1]; exact one_ne_zero
    have h0_cont : Continuous (fun w : GaugeSlice k c₀ ↦
        (conjIf g.1 (w.1 (g.2.1 ⟨0, by omega⟩)))⁻¹) :=
      ((continuous_conjIf g.1).comp
        ((continuous_apply _).comp continuous_subtype_val)).inv₀ h0_ne
    exact (continuous_const.mul h0_cont).mul
      ((continuous_conjIf g.1).comp ((continuous_apply _).comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    have h0_ne : ∀ w : GaugeSlice k c₀,
        conjIf (symInv g).1 (w.1 ((symInv g).2.1 ⟨0, by omega⟩)) ≠ 0 := fun w ↦ by
      rw [← norm_ne_zero_iff, conjIf_norm, w.2.1]; exact one_ne_zero
    have h0_cont : Continuous (fun w : GaugeSlice k c₀ ↦
        (conjIf (symInv g).1 (w.1 ((symInv g).2.1 ⟨0, by omega⟩)))⁻¹) :=
      ((continuous_conjIf (symInv g).1).comp
        ((continuous_apply _).comp continuous_subtype_val)).inv₀ h0_ne
    exact (continuous_const.mul h0_cont).mul
      ((continuous_conjIf (symInv g).1).comp ((continuous_apply _).comp continuous_subtype_val))

private lemma symAct_iInter_invariant {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} {z₀ : GaugeSlice k c₀} (S : Set (GaugeSlice k c₀))
    (h : {g : SymGroup (2 * (k + 1)) m // symActHomeomorph hc₀ g z₀ = z₀}) :
    (symActHomeomorph hc₀ h.1) ''
        (⋂ h' : {g : SymGroup (2 * (k + 1)) m // symActHomeomorph hc₀ g z₀ = z₀},
          (symActHomeomorph hc₀ h'.1) ⁻¹' S) =
      (⋂ h' : {g : SymGroup (2 * (k + 1)) m // symActHomeomorph hc₀ g z₀ = z₀},
        (symActHomeomorph hc₀ h'.1) ⁻¹' S) := by
  have hH_mul : ∀ h₁ h₂ : {g : SymGroup (2 * (k + 1)) m // symActHomeomorph hc₀ g z₀ = z₀},
      symActHomeomorph hc₀ (symMul h₁.1 h₂.1) z₀ = z₀ := fun h₁ h₂ ↦ by
    apply Subtype.ext
    change symActFun c₀ (symMul h₁.1 h₂.1) z₀.1 = z₀.1
    rw [← symActFun_mul hc₀ h₁.1 h₂.1 z₀.2.1,
      show symActFun c₀ h₂.1 z₀.1 = z₀.1 from congrArg Subtype.val h₂.2,
      show symActFun c₀ h₁.1 z₀.1 = z₀.1 from congrArg Subtype.val h₁.2]
  have hH_inv : ∀ h' : {g : SymGroup (2 * (k + 1)) m // symActHomeomorph hc₀ g z₀ = z₀},
      symActHomeomorph hc₀ (symInv h'.1) z₀ = z₀ := fun h' ↦ by
    have hstep := congrArg (symActHomeomorph hc₀ (symInv h'.1)) h'.2
    rw [← hstep]
    exact Subtype.ext (by
      change symActFun c₀ (symInv h'.1) (symActFun c₀ h'.1 z₀.1) = z₀.1
      rw [symActFun_mul hc₀ (symInv h'.1) h'.1 z₀.2.1, symMul_inv_left,
        symActFun_one hc₀ z₀.2.2])
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    refine Set.mem_iInter.mpr fun h' ↦ ?_
    rw [Set.mem_preimage]
    have hmul : symActHomeomorph hc₀ h'.1 (symActHomeomorph hc₀ h.1 w') =
        symActHomeomorph hc₀ (symMul h'.1 h.1) w' :=
      Subtype.ext (symActFun_mul hc₀ h'.1 h.1 w'.2.1)
    rw [hmul]
    exact Set.mem_iInter.mp hw' ⟨symMul h'.1 h.1, hH_mul h' h⟩
  · intro hw
    refine ⟨(symActHomeomorph hc₀ h.1).symm w, Set.mem_iInter.mpr fun h' ↦ ?_,
      (symActHomeomorph hc₀ h.1).apply_symm_apply w⟩
    rw [Set.mem_preimage]
    have hsymm : (symActHomeomorph hc₀ h.1).symm w = symActHomeomorph hc₀ (symInv h.1) w := rfl
    rw [hsymm]
    have hmul : symActHomeomorph hc₀ h'.1 (symActHomeomorph hc₀ (symInv h.1) w) =
        symActHomeomorph hc₀ (symMul h'.1 (symInv h.1)) w :=
      Subtype.ext (symActFun_mul hc₀ h'.1 (symInv h.1) w.2.1)
    rw [hmul]
    exact Set.mem_iInter.mp hw ⟨symMul h'.1 (symInv h.1), hH_mul h' ⟨_, hH_inv h⟩⟩

private lemma isWeightedSphericalDesign_comp_perm {N k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {R : ℝ} {m : Fin N → ℝ} {q : Fin N → V}
    (hdes : IsWeightedSphericalDesign R k m q) (π : Equiv.Perm (Fin N))
    (hm_perm : ∀ i, m (π i) = m i) :
    IsWeightedSphericalDesign R k m (fun i ↦ q (π i)) := by
  rw [isWeightedSphericalDesign_iff] at hdes ⊢
  rcases hdes with ⟨hR, hM, hm, hq, hquad⟩
  refine ⟨hR, hM, hm, fun i ↦ hq (π i), fun r L P hP ↦ ?_⟩
  have hsum : ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q (π i))) P =
      ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P := by
    calc ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q (π i))) P
      _ = ∑ i : Fin N, m (π i) * MvPolynomial.eval (fun j ↦ L j (q (π i))) P :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hm_perm i]
      _ = ∑ i : Fin N, m i * MvPolynomial.eval (fun j ↦ L j (q i)) P :=
        Equiv.sum_comp π (fun i ↦ m i * MvPolynomial.eval (fun j ↦ L j (q i)) P)
  rw [hsum]; exact hquad r L P hP

private lemma symActFun_linearIsometry_factor {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} (g : SymGroup (2 * (k + 1)) m)
    {w : Fin (2 * (k + 1)) → ℂ} (hw : ∀ j, ‖w j‖ = 1) :
    ∃ Q : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ j : Fin (2 * (k + 1)), symActFun c₀ g w j = Q (w (g.2.1 j)) := by
  let u_raw : ℂ := c₀ * (conjIf g.1 (w (g.2.1 ⟨0, by omega⟩)))⁻¹
  have hu_norm : ‖u_raw‖ = 1 := by
    dsimp only [u_raw]; rw [norm_mul, hc₀, one_mul, norm_inv, conjIf_norm, hw, inv_one]
  let u : Circle := ⟨u_raw, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  cases hb : g.1
  · refine ⟨Complex.conjLIE.trans (rotation u), fun j ↦ ?_⟩
    change symActFun c₀ g w j = (u : ℂ) * star (w (g.2.1 j))
    dsimp only [symActFun, conjIf, u, u_raw]
    rw [hb]
    rfl
  · refine ⟨rotation u, fun j ↦ ?_⟩
    change symActFun c₀ g w j = (u : ℂ) * w (g.2.1 j)
    dsimp only [symActFun, conjIf, u, u_raw]
    rw [hb]
    rfl

private lemma symActFun_isWeightedSimilar {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} (g : SymGroup (2 * (k + 1)) m)
    {w : Fin (2 * (k + 1)) → ℂ} (hw : ∀ j, ‖w j‖ = 1) :
    IsWeightedSimilar m w (symActFun c₀ g w) := by
  obtain ⟨Q, hQ⟩ := symActFun_linearIsometry_factor hc₀ g hw
  exact isWeightedSimilar_iff.mpr
    ⟨0, 1, Q, g.2.1, zero_lt_one, g.2.2, fun i ↦ by rw [zero_add, one_smul, hQ i]⟩

private lemma symActFun_isWeightedSphericalDesign {k : ℕ} {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} (g : SymGroup (2 * (k + 1)) m)
    {w : Fin (2 * (k + 1)) → ℂ} (hdes : IsWeightedSphericalDesign 1 k m w) :
    IsWeightedSphericalDesign 1 k m (symActFun c₀ g w) := by
  have hw := (isWeightedSphericalDesign_iff.mp hdes).2.2.2.1
  obtain ⟨Q, hQ⟩ := symActFun_linearIsometry_factor hc₀ g hw
  have h1 : IsWeightedSphericalDesign 1 k m (fun i ↦ w (g.2.1 i)) :=
    isWeightedSphericalDesign_comp_perm hdes g.2.1 g.2.2
  have h2 : symActFun c₀ g w = Q ∘ (fun i ↦ w (g.2.1 i)) := funext hQ
  rw [h2]
  exact IsWeightedSphericalDesign.linearIsometryEquiv h1 Q

private lemma isWeightedSimilar_gauge_iff {k : ℕ} (hk : 1 ≤ k) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    {m : Fin (2 * (k + 1)) → ℝ} (hM : 0 < totalMass m)
    {w₁ w₂ : GaugeSlice k c₀}
    (hdes₁ : IsWeightedSphericalDesign 1 k m w₁.1)
    (hdes₂ : IsWeightedSphericalDesign 1 k m w₂.1) :
    IsWeightedSimilar m w₁.1 w₂.1 ↔
      ∃ g : SymGroup (2 * (k + 1)) m, symActHomeomorph hc₀ g w₁ = w₂ := by
  constructor
  · intro hsim
    obtain ⟨u, π, hm_perm, hcase⟩ := isWeightedSimilar_circle_imp_unit_or_conj hM
      (weightedDesign_barycenter_eq_zero hk hdes₁)
      (weightedDesign_barycenter_eq_zero hk hdes₂)
      w₁.2.1 w₂.2.1 ⟨⟨0, by omega⟩⟩ hsim
    have hw20 : w₂.1 ⟨0, by omega⟩ = c₀ := w₂.2.2
    rcases hcase with hrot | hrefl
    · refine ⟨(true, ⟨π, hm_perm⟩), Subtype.ext (funext fun j ↦ ?_)⟩
      have h0 : c₀ = (u : ℂ) * w₁.1 (π ⟨0, by omega⟩) := hw20.symm.trans (hrot ⟨0, by omega⟩)
      have hne : w₁.1 (π ⟨0, by omega⟩) ≠ 0 := by
        rw [← norm_ne_zero_iff, w₁.2.1]; exact one_ne_zero
      have hu_eq : c₀ * (w₁.1 (π ⟨0, by omega⟩))⁻¹ = (u : ℂ) := by
        calc c₀ * (w₁.1 (π ⟨0, by omega⟩))⁻¹
          _ = ((u : ℂ) * w₁.1 (π ⟨0, by omega⟩)) * (w₁.1 (π ⟨0, by omega⟩))⁻¹ :=
            congrArg (· * _) h0
          _ = (u : ℂ) := mul_inv_cancel_right₀ hne _
      change c₀ * (w₁.1 (π ⟨0, by omega⟩))⁻¹ * w₁.1 (π j) = w₂.1 j
      rw [hu_eq, ← hrot j]
    · refine ⟨(false, ⟨π, hm_perm⟩), Subtype.ext (funext fun j ↦ ?_)⟩
      have h0 : c₀ = (u : ℂ) * star (w₁.1 (π ⟨0, by omega⟩)) :=
        hw20.symm.trans (hrefl ⟨0, by omega⟩)
      have hne : star (w₁.1 (π ⟨0, by omega⟩)) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_star, w₁.2.1]; exact one_ne_zero
      have hu_eq : c₀ * (star (w₁.1 (π ⟨0, by omega⟩)))⁻¹ = (u : ℂ) := by
        calc c₀ * (star (w₁.1 (π ⟨0, by omega⟩)))⁻¹
          _ = ((u : ℂ) * star (w₁.1 (π ⟨0, by omega⟩))) *
              (star (w₁.1 (π ⟨0, by omega⟩)))⁻¹ :=
            congrArg (· * _) h0
          _ = (u : ℂ) := mul_inv_cancel_right₀ hne _
      change c₀ * (star (w₁.1 (π ⟨0, by omega⟩)))⁻¹ * star (w₁.1 (π j)) = w₂.1 j
      rw [hu_eq, ← hrefl j]
  · rintro ⟨g, hg⟩
    rw [← hg]
    exact symActFun_isWeightedSimilar hc₀ g w₁.2.1

end GaugeSliceSymmetry

/-! ### 2. Relative-angle chart and 1D covering / local covering dimension -/

section OpenMassModuliDimension

private def relAngExpr (k : ℕ) (φ₀ : ℝ) (c₀ : ℂ) (z : Fin (2 * (k + 1)) → ℂ) : ℂ :=
  c₀ * (z ⟨0, by omega⟩)⁻¹ * z ⟨k + 1, by omega⟩ * Complex.exp (-((φ₀ : ℂ) * Complex.I))

private def relParam (k : ℕ) (φ₀ : ℝ) (c₀ : ℂ) (z : Fin (2 * (k + 1)) → ℂ) : ℝ :=
  φ₀ + Complex.arg (relAngExpr k φ₀ c₀ z)

private lemma isOpen_relParamDomain (k : ℕ) (φ₀ : ℝ) (c₀ : ℂ) :
    IsOpen {z : Fin (2 * (k + 1)) → ℂ |
      z ⟨0, by omega⟩ ≠ 0 ∧ 0 < (relAngExpr k φ₀ c₀ z).re} := by
  let U_nz : Set (Fin (2 * (k + 1)) → ℂ) := {z | z ⟨0, by omega⟩ ≠ 0}
  have hU_nz : IsOpen U_nz :=
    isOpen_ne_fun (continuous_apply (⟨0, by omega⟩ : Fin (2 * (k + 1)))) continuous_const
  have hcont_re : ContinuousOn (fun z : Fin (2 * (k + 1)) → ℂ ↦ (relAngExpr k φ₀ c₀ z).re)
      U_nz := by
    intro z hz
    have h0 : ContinuousAt (fun w : Fin (2 * (k + 1)) → ℂ ↦ (w ⟨0, by omega⟩)⁻¹) z :=
      (continuous_apply (⟨0, by omega⟩ : Fin (2 * (k + 1)))).continuousAt.inv₀ hz
    have hE : ContinuousAt (relAngExpr k φ₀ c₀) z :=
      ((continuousAt_const.mul h0).mul
        (continuous_apply (⟨k + 1, by omega⟩ : Fin (2 * (k + 1)))).continuousAt).mul
        continuousAt_const
    exact (Complex.continuous_re.continuousAt.comp hE).continuousWithinAt
  have hopen_sub := hcont_re.isOpen_inter_preimage hU_nz (isOpen_Ioi (a := (0 : ℝ)))
  convert hopen_sub using 1
  ext z; simp [U_nz, Set.mem_inter_iff]

private lemma continuousOn_relParam (k : ℕ) (φ₀ : ℝ) (c₀ : ℂ) :
    ContinuousOn (relParam k φ₀ c₀)
      {z : Fin (2 * (k + 1)) → ℂ | z ⟨0, by omega⟩ ≠ 0 ∧ 0 < (relAngExpr k φ₀ c₀ z).re} := by
  intro z hz
  have h0 : ContinuousAt (fun w : Fin (2 * (k + 1)) → ℂ ↦ (w ⟨0, by omega⟩)⁻¹) z :=
    (continuous_apply (⟨0, by omega⟩ : Fin (2 * (k + 1)))).continuousAt.inv₀ hz.1
  have hE : ContinuousAt (relAngExpr k φ₀ c₀) z :=
    ((continuousAt_const.mul h0).mul
      (continuous_apply (⟨k + 1, by omega⟩ : Fin (2 * (k + 1)))).continuousAt).mul
      continuousAt_const
  have hslit : relAngExpr k φ₀ c₀ z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hz.2)
  exact (continuousAt_const.add
    ((Complex.continuousAt_arg hslit).comp hE)).continuousWithinAt

private lemma relAngExpr_eq_exp {k : ℕ} {φ₀ t : ℝ} {c₀ : ℂ}
    {θ : Fin (2 * (k + 1)) → ℝ} {u : Circle} {z : Fin (2 * (k + 1)) → ℂ}
    (hc₀ : c₀ = Complex.exp ((θ ⟨0, by omega⟩ : ℂ) * Complex.I))
    (hrel : θ ⟨k + 1, by omega⟩ = t)
    (hz : ∀ j : Fin (2 * (k + 1)), z j = (u : ℂ) * circleAngleConfig θ j) :
    relAngExpr k φ₀ c₀ z = Complex.exp (((t - φ₀ : ℝ) : ℂ) * Complex.I) := by
  dsimp only [relAngExpr]
  rw [hz ⟨0, by omega⟩, hz ⟨k + 1, by omega⟩, circleAngleConfig_apply, circleAngleConfig_apply,
    hrel, ← hc₀, mul_inv]
  have hc_ne : c₀ ≠ 0 := by rw [hc₀]; exact Complex.exp_ne_zero _
  have hu_ne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  calc c₀ * ((u : ℂ)⁻¹ * c₀⁻¹) * ((u : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
        Complex.exp (-((φ₀ : ℂ) * Complex.I))
    _ = (c₀ * c₀⁻¹) * ((u : ℂ)⁻¹ * (u : ℂ)) *
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-((φ₀ : ℂ) * Complex.I))) := by ring
    _ = Complex.exp (((t - φ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_inv_cancel₀ hc_ne, inv_mul_cancel₀ hu_ne, one_mul, one_mul, ← Complex.exp_add]
      congr 1; push_cast; ring

private lemma relParam_eq_of_mem_Ioo {k : ℕ} {φ₀ δ t : ℝ} (hδ : δ ≤ Real.pi / 2)
    (ht : t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ)) {c₀ : ℂ} {θ : Fin (2 * (k + 1)) → ℝ} {u : Circle}
    {z : Fin (2 * (k + 1)) → ℂ}
    (hc₀ : c₀ = Complex.exp ((θ ⟨0, by omega⟩ : ℂ) * Complex.I))
    (hrel : θ ⟨k + 1, by omega⟩ = t)
    (hz : ∀ j : Fin (2 * (k + 1)), z j = (u : ℂ) * circleAngleConfig θ j) :
    z ⟨0, by omega⟩ ≠ 0 ∧ 0 < (relAngExpr k φ₀ c₀ z).re ∧ relParam k φ₀ c₀ z = t := by
  have hz0 : z ⟨0, by omega⟩ ≠ 0 := by
    rw [hz ⟨0, by omega⟩, circleAngleConfig_apply]
    exact mul_ne_zero (Circle.coe_ne_zero u) (Complex.exp_ne_zero _)
  have hE := @relAngExpr_eq_exp k φ₀ t c₀ θ u z hc₀ hrel hz
  have ht_half : t - φ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hre_pos : 0 < (relAngExpr k φ₀ c₀ z).re := by
    rw [hE, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith [Real.cos_pos_of_mem_Ioo ht_half]
  have harg : Complex.arg (relAngExpr k φ₀ c₀ z) = t - φ₀ := by
    rw [hE, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I
      ⟨by linarith [ht_half.1, Real.pi_pos], by linarith [ht_half.2, Real.pi_pos]⟩
  refine ⟨hz0, hre_pos, ?_⟩
  dsimp only [relParam]
  rw [harg]; ring

private lemma coveringDim_subset_real_of_Icc {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ S) : coveringDim S = (1 : WithBot ℕ∞) := by
  have : TotallyNormalSpace ℝ := totallyNormalSpace_real
  have hle : HasCoveringDimLE S 1 := hasCoveringDimLE_subtype S hasCoveringDimLE_real_one
  have hnlt : ¬ HasCoveringDimLT S 1 := by
    intro hlt
    have hclosed : IsClosed ((Subtype.val : S → ℝ) ⁻¹' Set.Icc a b) :=
      isClosed_Icc.preimage continuous_subtype_val
    have hsub_lt : HasCoveringDimLT ((Subtype.val : S → ℝ) ⁻¹' Set.Icc a b) 1 :=
      hclosed.hasCoveringDimLT hlt
    have he : ((Subtype.val : S → ℝ) ⁻¹' Set.Icc a b) ≃ₜ Set.Icc a b :=
      Set.subtypePreimageHomeomorph hsub
    have hIcc_lt : HasCoveringDimLT (Set.Icc a b) 1 := (he.hasCoveringDimLT 1).mp hsub_lt
    have hdim_lt : coveringDim (Set.Icc a b) < 1 := coveringDim_lt_iff.mpr hIcc_lt
    rw [coveringDim_Icc_of_lt hab] at hdim_lt
    exact (lt_irrefl (1 : WithBot ℕ∞)) hdim_lt
  exact coveringDim_eq 1 hle hnlt

private def gaugeSubsetHomeomorphReal {k : ℕ} {c₀ : ℂ} {φ₀ δ : ℝ}
    {D_m : Set (GaugeSlice k c₀)} (e_D : Set.Ioo (φ₀ - δ) (φ₀ + δ) ≃ₜ D_m)
    {S : Set (GaugeSlice k c₀)} (hSD : S ⊆ D_m) :
    S ≃ₜ ((Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) ''
      (e_D ⁻¹' ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' S))) :=
  let he₁ : S ≃ₜ ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' S) :=
    (Set.subtypePreimageHomeomorph hSD).symm
  let he₂ : ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' S) ≃ₜ
      (e_D ⁻¹' ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' S)) :=
    { toFun := fun x ↦ ⟨e_D.symm x.1, by simp [x.2]⟩
      invFun := fun y ↦ ⟨e_D y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (e_D.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e_D.symm_apply_apply y.1)
      continuous_toFun := (e_D.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e_D.continuous.comp continuous_subtype_val).subtype_mk _ }
  let he₃ : (e_D ⁻¹' ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' S)) ≃ₜ
      ((Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) ''
        (e_D ⁻¹' ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' S))) :=
    Set.subtypeImageHomeomorph _
  (he₁.trans he₂).trans he₃

/-- **Theorem 1.11 (`\label{thm:open-mass-persistence}`, topological moduli dimension)**:
fix $k \ge 2$ and $\phi_0 \in \mathbb{R}$ such that $X_{\phi_0}^{(k)}$ is collision-free
($e^{i(k+1)\phi_0} \ne 1$). Then there exist an open neighborhood $\mathcal{U}$ of
$(1,\ldots,1) \in \mathbb{R}^{2(k+1)}$, a radius $\delta \in (0, \pi/2]$, an open configuration
neighborhood $W_{\mathrm{cfg}} \subset \mathbb{C}^{2(k+1)}$ of $X_{\phi_0}^{(k)}$, and a
smooth ($C^\infty$) family
$\theta : \mathcal{U} \times (\phi_0 - \delta, \phi_0 + \delta) \to \mathbb{R}^{2(k+1)}$
anchored at $\theta(m^0, \phi_0) = \theta^0$ such that for **every** mass vector
$m \in \mathcal{U}$:
1. $m_i > 0$ for all $i$.
2. There exist a finite stabilizer group $H_m$ acting on the rotation-gauged slice, an open
   configuration neighborhood $W_{m,\mathrm{cfg}} \subseteq W_{\mathrm{cfg}}$ containing both
   $X_{\phi_0}^{(k)}$ and $z_m(\phi_0) = e^{i\theta(m, \phi_0)}$, a compact $H_m$-invariant
   neighborhood $K_{\mathrm{dom}}$ and open $H_m$-invariant neighborhood
   $W_{\mathrm{dom}} \subseteq K_{\mathrm{dom}}$ of $z_m(\phi_0)$ consisting of collision-free,
   strictly convex central configurations for $\sigma = 2k$, and sets $M_W \subseteq M_K$ inside
   `nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m`.
3. Every weighted spherical $k$-design for $m$ in $W_{m,\mathrm{cfg}}$ is collision-free, strictly
   convex, and a central configuration for $\sigma = 2k$, and the similarity quotient of all
   weighted $k$-designs for $m$ in $W_{m,\mathrm{cfg}}$ equals $M_W$.
4. On $K_{\mathrm{dom}}$, similarity identification in `nonCollapsedWeightedModuli` coincides
   strictly with $H_m$-orbits; $M_K$ is compact and closed, $M_W$ is open in $M_K$,
   `coveringDim M_K = 1`, `localCoveringDim M_K = 1`, `coveringDim M_W = 1`,
   `localCoveringDim M_W = 1`, and $M_W$ is infinite. -/
theorem openMassPersistence_moduli_dimension {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    ∃ (U : Set (Fin (2 * (k + 1)) → ℝ)) (δ : ℝ)
      (W_cfg : Set (Fin (2 * (k + 1)) → ℂ))
      (θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ)),
      IsOpen U ∧ equalMassVec k ∈ U ∧ 0 < δ ∧ δ ≤ Real.pi / 2 ∧
      IsOpen W_cfg ∧ circleAngleConfig (baseTwoNgonAngles k φ₀) ∈ W_cfg ∧
      ContDiffOn ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × ℝ ↦ θSol p.1 p.2)
        (U ×ˢ Set.Ioo (φ₀ - δ) (φ₀ + δ)) ∧
      θSol (equalMassVec k) φ₀ = baseTwoNgonAngles k φ₀ ∧
      ∀ m ∈ U, (∀ i : Fin (2 * (k + 1)), 0 < m i) ∧
        ∃ (H : Type) (_ : Finite H)
          (act : H → (Fin (2 * (k + 1)) → ℂ) → (Fin (2 * (k + 1)) → ℂ))
          (W_m_cfg K_dom W_dom : Set (Fin (2 * (k + 1)) → ℂ))
          (M_K M_W : Set (nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m)),
          IsOpen W_m_cfg ∧ W_m_cfg ⊆ W_cfg ∧
          circleAngleConfig (baseTwoNgonAngles k φ₀) ∈ W_m_cfg ∧
          circleAngleConfig (θSol m φ₀) ∈ W_m_cfg ∧
          IsCompact K_dom ∧ IsClosed K_dom ∧
          circleAngleConfig (θSol m φ₀) ∈ W_dom ∧ W_dom ⊆ K_dom ∧
          K_dom ⊆ {z ∈ W_cfg | IsWeightedSphericalDesign 1 k m z ∧ IsCollisionFree z ∧
            IsStrictlyConvexConfig z ∧ IsHomogeneousCentralConfig (2 * k) m z} ∧
          (∀ z ∈ W_m_cfg, IsWeightedSphericalDesign 1 k m z →
            IsCollisionFree z ∧ IsStrictlyConvexConfig z ∧
            IsHomogeneousCentralConfig (2 * k) m z) ∧
          (∀ h : H, act h (circleAngleConfig (θSol m φ₀)) = circleAngleConfig (θSol m φ₀) ∧
            act h '' K_dom = K_dom ∧ act h '' W_dom = W_dom) ∧
          (∀ z₁ : nonCollapsedConfigs (2 * (k + 1)) ℂ, z₁.1 ∈ K_dom →
            ∀ z₂ : nonCollapsedConfigs (2 * (k + 1)) ℂ, z₂.1 ∈ K_dom →
              (Quotient.mk (nonCollapsedWeightedSetoid (2 * (k + 1)) ℂ m) z₁ =
                Quotient.mk (nonCollapsedWeightedSetoid (2 * (k + 1)) ℂ m) z₂ ↔
                ∃ h : H, act h z₁.1 = z₂.1)) ∧
          IsCompact M_K ∧ IsClosed M_K ∧ M_W ⊆ M_K ∧
          IsOpen ((Subtype.val : M_K → nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m) ⁻¹' M_W) ∧
          M_K = Quotient.mk (nonCollapsedWeightedSetoid (2 * (k + 1)) ℂ m) ''
            {z : nonCollapsedConfigs (2 * (k + 1)) ℂ | z.1 ∈ K_dom} ∧
          M_W = Quotient.mk (nonCollapsedWeightedSetoid (2 * (k + 1)) ℂ m) ''
            {z : nonCollapsedConfigs (2 * (k + 1)) ℂ |
              z.1 ∈ W_m_cfg ∧ IsWeightedSphericalDesign 1 k m z.1} ∧
          M_W = Quotient.mk (nonCollapsedWeightedSetoid (2 * (k + 1)) ℂ m) ''
            {z : nonCollapsedConfigs (2 * (k + 1)) ℂ | z.1 ∈ W_dom} ∧
          coveringDim M_K = (1 : WithBot ℕ∞) ∧
          localCoveringDim M_K = (1 : WithBot ℕ∞) ∧
          coveringDim M_W = (1 : WithBot ℕ∞) ∧
          localCoveringDim M_W = (1 : WithBot ℕ∞) ∧
          M_W.Infinite := by
  classical
  obtain ⟨U, δ, W_cfg, θSol, hU_open, hm₀U, hδ_pos, hδ_le_half, hW_cfg_open, hz₀_W_cfg,
      hθ_cd, hm_pos, hθ_self, hpointwise, hexhaust, _, _⟩ :=
    openMassPersistence_main hk hexp
  refine ⟨U, δ, W_cfg, θSol, hU_open, hm₀U, hδ_pos, hδ_le_half, hW_cfg_open, hz₀_W_cfg,
    hθ_cd, hθ_self, fun m hmU ↦ ⟨hm_pos m hmU, ?_⟩⟩
  let θ₀ : Fin (2 * (k + 1)) → ℝ := baseTwoNgonAngles k φ₀
  let c₀ : ℂ := Complex.exp ((θ₀ ⟨0, by omega⟩ : ℂ) * Complex.I)
  have hc₀ : ‖c₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hM_pos : 0 < totalMass m := by
    rw [totalMass_def]
    exact Finset.sum_pos (fun i _ ↦ hm_pos m hmU i) Finset.univ_nonempty
  have hφ₀_Ioo : φ₀ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ) := ⟨by linarith, by linarith⟩
  have hz_gauge (t : ℝ) (ht : t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ)) :
      (∀ j, ‖circleAngleConfig (θSol m t) j‖ = 1) ∧
        circleAngleConfig (θSol m t) ⟨0, by omega⟩ = c₀ := by
    refine ⟨norm_circleAngleConfig _, ?_⟩
    rw [circleAngleConfig_apply, (hpointwise m hmU t ht).1]
  let z_g : Set.Ioo (φ₀ - δ) (φ₀ + δ) → GaugeSlice k c₀ := fun t ↦
    ⟨circleAngleConfig (θSol m t.1), (hz_gauge t.1 t.2).1, (hz_gauge t.1 t.2).2⟩
  have hz_g_cont : Continuous z_g := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    have hθ_cont : Continuous (fun t : Set.Ioo (φ₀ - δ) (φ₀ + δ) ↦ θSol m t.1) := by
      have hp : Continuous (fun t : Set.Ioo (φ₀ - δ) (φ₀ + δ) ↦ (m, t.1)) :=
        continuous_const.prodMk continuous_subtype_val
      have hcd : ContinuousOn (fun p : (Fin (2 * (k + 1)) → ℝ) × ℝ ↦ θSol p.1 p.2)
          (U ×ˢ Set.Ioo (φ₀ - δ) (φ₀ + δ)) := hθ_cd.continuousOn
      exact hcd.comp_continuous hp fun t ↦ Set.mk_mem_prod hmU t.2
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_apply j).comp hθ_cont)).mul continuous_const)
  let D_m : Set (GaugeSlice k c₀) :=
    {w | w.1 ∈ W_cfg ∧ IsWeightedSphericalDesign 1 k m w.1}
  have hz_g_mem (t : Set.Ioo (φ₀ - δ) (φ₀ + δ)) : z_g t ∈ D_m :=
    ⟨(hpointwise m hmU t.1 t.2).2.2.1, (hpointwise m hmU t.1 t.2).2.2.2.2.2.1⟩
  have hD_m_eq (w : D_m) :
      ∃ t : Set.Ioo (φ₀ - δ) (φ₀ + δ), z_g t = w.1 := by
    obtain ⟨⟨t, ht, u, hzu⟩, _, _, _, _⟩ := hexhaust m hmU w.1.1 w.2.1 w.2.2
    have hc₀_eq : (u : ℂ) * c₀ = c₀ := by
      have h0 := hzu ⟨0, by omega⟩
      rw [w.1.2.2, circleAngleConfig_apply, (hpointwise m hmU t ht).1] at h0
      exact h0.symm
    have hc₀_ne : c₀ ≠ 0 := by rw [← norm_ne_zero_iff, hc₀]; exact one_ne_zero
    have hu1 : (u : ℂ) = 1 := mul_right_cancel₀ hc₀_ne (by simpa using hc₀_eq)
    exact ⟨⟨t, ht⟩, Subtype.ext (funext fun j ↦ by simpa [z_g, hu1] using (hzu j).symm)⟩
  let invD_m : D_m → Set.Ioo (φ₀ - δ) (φ₀ + δ) := fun w ↦
    ⟨relParam k φ₀ c₀ w.1.1, by
      obtain ⟨t, ht⟩ := hD_m_eq w
      have hrel := relParam_eq_of_mem_Ioo hδ_le_half t.2
        (hc₀ := show c₀ = Complex.exp ((θSol m t.1 ⟨0, by omega⟩ : ℂ) * Complex.I) by
          rw [(hpointwise m hmU t.1 t.2).1])
        (hpointwise m hmU t.1 t.2).2.1
        (u := 1) (fun j ↦ by
          change w.1.1 j = (1 : ℂ) * circleAngleConfig (θSol m t.1) j
          rw [one_mul, ← ht])
      rw [hrel.2.2]; exact t.2⟩
  have hinvD_cont : Continuous invD_m := by
    refine Continuous.subtype_mk ?_ _
    have hsub_val : Continuous (fun u : D_m ↦ u.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hcont_at : ∀ w : D_m, ContinuousAt (fun u : D_m ↦ relParam k φ₀ c₀ u.1.1) w := fun w ↦ by
      obtain ⟨t, ht⟩ := hD_m_eq w
      have hrel := relParam_eq_of_mem_Ioo hδ_le_half t.2
        (hc₀ := show c₀ = Complex.exp ((θSol m t.1 ⟨0, by omega⟩ : ℂ) * Complex.I) by
          rw [(hpointwise m hmU t.1 t.2).1])
        (hpointwise m hmU t.1 t.2).2.1
        (u := 1) (fun j ↦ by
          change w.1.1 j = (1 : ℂ) * circleAngleConfig (θSol m t.1) j
          rw [one_mul, ← ht])
      have hdom : w.1.1 ∈ {z : Fin (2 * (k + 1)) → ℂ |
          z ⟨0, by omega⟩ ≠ 0 ∧ 0 < (relAngExpr k φ₀ c₀ z).re} := ⟨hrel.1, hrel.2.1⟩
      have h_at := (continuousOn_relParam k φ₀ c₀ w.1.1 hdom).continuousAt
        ((isOpen_relParamDomain k φ₀ c₀).mem_nhds hdom)
      exact h_at.comp (f := fun u : D_m ↦ u.1.1) (x := w) hsub_val.continuousAt
    exact continuous_iff_continuousAt.mpr hcont_at
  let e_D : Set.Ioo (φ₀ - δ) (φ₀ + δ) ≃ₜ D_m :=
    { toFun := fun t ↦ ⟨z_g t, hz_g_mem t⟩
      invFun := invD_m
      left_inv := fun t ↦ Subtype.ext (by
        have hrel := relParam_eq_of_mem_Ioo hδ_le_half t.2
          (hc₀ := show c₀ = Complex.exp ((θSol m t.1 ⟨0, by omega⟩ : ℂ) * Complex.I) by
            rw [(hpointwise m hmU t.1 t.2).1])
          (hpointwise m hmU t.1 t.2).2.1
          (u := 1) (fun j ↦ by change (z_g t).1 j = (1 : ℂ) * (z_g t).1 j; rw [one_mul])
        exact hrel.2.2)
      right_inv := fun w ↦ Subtype.ext (by
        obtain ⟨t, ht⟩ := hD_m_eq w
        have hrel := relParam_eq_of_mem_Ioo hδ_le_half t.2
          (hc₀ := show c₀ = Complex.exp ((θSol m t.1 ⟨0, by omega⟩ : ℂ) * Complex.I) by
            rw [(hpointwise m hmU t.1 t.2).1])
          (hpointwise m hmU t.1 t.2).2.1
          (u := 1) (fun j ↦ by
            change w.1.1 j = (1 : ℂ) * circleAngleConfig (θSol m t.1) j
            rw [one_mul, ← ht])
        change z_g ⟨relParam k φ₀ c₀ w.1.1, _⟩ = w.1
        have h_eq : (⟨relParam k φ₀ c₀ w.1.1, by rw [hrel.2.2]; exact t.2⟩ :
            Set.Ioo (φ₀ - δ) (φ₀ + δ)) = t := Subtype.ext hrel.2.2
        rw [h_eq, ht])
      continuous_toFun := hz_g_cont.subtype_mk _
      continuous_invFun := hinvD_cont }
  let z₀_g : GaugeSlice k c₀ := z_g ⟨φ₀, hφ₀_Ioo⟩
  let H_m : Type := {g : SymGroup (2 * (k + 1)) m // symActHomeomorph hc₀ g z₀_g = z₀_g}
  have hH_fin : Finite H_m := Subtype.finite
  let sepNhds (g : SymGroup (2 * (k + 1)) m) : Set (GaugeSlice k c₀) :=
    if h : symActHomeomorph hc₀ g z₀_g = z₀_g then Set.univ
    else
      let U₁ := (t2_separation (Ne.symm h)).choose
      let U₂ := (t2_separation (Ne.symm h)).choose_spec.choose
      U₁ ∩ (symActHomeomorph hc₀ g) ⁻¹' U₂
  have hsep_open (g : SymGroup (2 * (k + 1)) m) : IsOpen (sepNhds g) := by
    dsimp only [sepNhds]
    split_ifs with h
    · exact isOpen_univ
    · exact (t2_separation (Ne.symm h)).choose_spec.choose_spec.1.inter
        ((t2_separation (Ne.symm h)).choose_spec.choose_spec.2.1.preimage
          (symActHomeomorph hc₀ g).continuous)
  have hsep_mem (g : SymGroup (2 * (k + 1)) m) : z₀_g ∈ sepNhds g := by
    dsimp only [sepNhds]
    split_ifs with h
    · exact Set.mem_univ _
    · refine ⟨(t2_separation (Ne.symm h)).choose_spec.choose_spec.2.2.1, ?_⟩
      rw [Set.mem_preimage]
      exact (t2_separation (Ne.symm h)).choose_spec.choose_spec.2.2.2.1
  have hsep_disj (g : SymGroup (2 * (k + 1)) m) (h : symActHomeomorph hc₀ g z₀_g ≠ z₀_g)
      {w₁ w₂ : GaugeSlice k c₀} (hw₁ : w₁ ∈ sepNhds g) (hw₂ : w₂ ∈ sepNhds g) :
      symActHomeomorph hc₀ g w₁ ≠ w₂ := by
    dsimp only [sepNhds] at hw₁ hw₂
    split_ifs at hw₁ hw₂ with h'
    · exact False.elim (h h')
    · intro heq
      have h1 := hw₁.2
      rw [Set.mem_preimage, heq] at h1
      exact (t2_separation (Ne.symm h')).choose_spec.choose_spec.2.2.2.2.le_bot ⟨hw₂.1, h1⟩
  let U₁_Z : Set (GaugeSlice k c₀) :=
    (Subtype.val ⁻¹' W_cfg) ∩ ⋂ g : SymGroup (2 * (k + 1)) m, sepNhds g
  have hU₁_open : IsOpen U₁_Z :=
    (hW_cfg_open.preimage continuous_subtype_val).inter (isOpen_iInter_of_finite hsep_open)
  have hz₀_U₁ : z₀_g ∈ U₁_Z :=
    ⟨(hpointwise m hmU φ₀ hφ₀_Ioo).2.2.1, Set.mem_iInter.mpr hsep_mem⟩
  let U₀_Z : Set (GaugeSlice k c₀) := ⋂ h : H_m, (symActHomeomorph hc₀ h.1) ⁻¹' U₁_Z
  have hU₀_open : IsOpen U₀_Z := isOpen_iInter_of_finite fun h ↦
    hU₁_open.preimage (symActHomeomorph hc₀ h.1).continuous
  have hz₀_U₀ : z₀_g ∈ U₀_Z := Set.mem_iInter.mpr fun h ↦ by
    rw [Set.mem_preimage, h.2]; exact hz₀_U₁
  have hU₀_sub_U₁ : U₀_Z ⊆ U₁_Z := fun w hw ↦ by
    have h1 := Set.mem_iInter.mp hw ⟨symOne m, Subtype.ext (symActFun_one hc₀ z₀_g.2.2)⟩
    rwa [Set.mem_preimage, show symActHomeomorph hc₀ (symOne m) w = w from
      Subtype.ext (symActFun_one hc₀ w.2.2)] at h1
  let U₀_t : Set (Set.Ioo (φ₀ - δ) (φ₀ + δ)) := z_g ⁻¹' U₀_Z
  have hU₀_t_open : IsOpen U₀_t := hU₀_open.preimage hz_g_cont
  have hφ₀_U₀_t : (⟨φ₀, hφ₀_Ioo⟩ : Set.Ioo (φ₀ - δ) (φ₀ + δ)) ∈ U₀_t := hz₀_U₀
  obtain ⟨U_t_amb, hU_t_amb_open, hU_t_amb_eq⟩ := isOpen_induced_iff.mp hU₀_t_open
  have hφ₀_U_t_amb : φ₀ ∈ U_t_amb := (Set.ext_iff.mp hU_t_amb_eq ⟨φ₀, hφ₀_Ioo⟩).mpr hφ₀_U₀_t
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
    Metric.isOpen_iff.mp (hU_t_amb_open.inter isOpen_Ioo) φ₀ ⟨hφ₀_U_t_amb, hφ₀_Ioo⟩
  let δ₁ : ℝ := r₁ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hIcc₁_sub : Set.Icc (φ₀ - δ₁) (φ₀ + δ₁) ⊆ U_t_amb ∩ Set.Ioo (φ₀ - δ) (φ₀ + δ) :=
    fun t ht ↦ hr₁_ball (Metric.mem_ball.mpr (by
      dsimp only [δ₁] at ht
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hr₁_pos]))
  have hIcc₁_Ioo : Set.Icc (φ₀ - δ₁) (φ₀ + δ₁) ⊆ Set.Ioo (φ₀ - δ) (φ₀ + δ) :=
    fun _ ht ↦ (hIcc₁_sub ht).2
  let B_Icc_D : Set D_m := e_D '' ((Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) ⁻¹'
    Set.Icc (φ₀ - δ₁) (φ₀ + δ₁))
  let B_Ioo_D : Set D_m := e_D '' ((Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) ⁻¹'
    Set.Ioo (φ₀ - δ₁) (φ₀ + δ₁))
  let B_Icc : Set (GaugeSlice k c₀) := (Subtype.val : D_m → GaugeSlice k c₀) '' B_Icc_D
  let B_Ioo : Set (GaugeSlice k c₀) := (Subtype.val : D_m → GaugeSlice k c₀) '' B_Ioo_D
  have hBIcc_sub_U₀ : B_Icc ⊆ U₀_Z := by
    rintro w ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact (Set.ext_iff.mp hU_t_amb_eq t).mp (hIcc₁_sub ht).1
  have hBIcc_comp : IsCompact B_Icc := by
    let he_Icc : ((Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) ⁻¹'
        Set.Icc (φ₀ - δ₁) (φ₀ + δ₁)) ≃ₜ Set.Icc (φ₀ - δ₁) (φ₀ + δ₁) :=
      Set.subtypePreimageHomeomorph hIcc₁_Ioo
    have : CompactSpace ((Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) ⁻¹'
        Set.Icc (φ₀ - δ₁) (φ₀ + δ₁)) := he_Icc.symm.compactSpace
    exact ((isCompact_iff_compactSpace.mpr inferInstance).image
      e_D.continuous).image continuous_subtype_val
  have hBIcc_closed : IsClosed B_Icc := hBIcc_comp.isClosed
  have hBIoo_D_open : IsOpen B_Ioo_D :=
    e_D.isOpenMap _ (isOpen_Ioo.preimage continuous_subtype_val)
  obtain ⟨O_Z, hO_Z_open, hO_Z_eq⟩ := isOpen_induced_iff.mp hBIoo_D_open
  have hB_Ioo_eq : B_Ioo = D_m ∩ O_Z := by
    ext w
    simp only [B_Ioo, Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (Set.ext_iff.mp hO_Z_eq x).mpr hx⟩
    · rintro ⟨hwD, hwO⟩
      exact ⟨⟨w, hwD⟩, (Set.ext_iff.mp hO_Z_eq ⟨w, hwD⟩).mp hwO, rfl⟩
  let K_dom_g : Set (GaugeSlice k c₀) := ⋂ h : H_m, (symActHomeomorph hc₀ h.1) ⁻¹' B_Icc
  let W_dom_g : Set (GaugeSlice k c₀) := ⋂ h : H_m, (symActHomeomorph hc₀ h.1) ⁻¹' B_Ioo
  have hK_g_closed : IsClosed K_dom_g :=
    isClosed_iInter fun h ↦ hBIcc_closed.preimage (symActHomeomorph hc₀ h.1).continuous
  have hK_g_sub_B : K_dom_g ⊆ B_Icc := fun w hw ↦ by
    have h1 := Set.mem_iInter.mp hw ⟨symOne m, Subtype.ext (symActFun_one hc₀ z₀_g.2.2)⟩
    rwa [Set.mem_preimage, show symActHomeomorph hc₀ (symOne m) w = w from
      Subtype.ext (symActFun_one hc₀ w.2.2)] at h1
  have hK_g_comp : IsCompact K_dom_g := hBIcc_comp.of_isClosed_subset hK_g_closed hK_g_sub_B
  have hK_g_sub_U₀ : K_dom_g ⊆ U₀_Z := hK_g_sub_B.trans hBIcc_sub_U₀
  have hK_g_sub_D : K_dom_g ⊆ D_m := fun w hw ↦ by
    rcases hK_g_sub_B hw with ⟨x, _, rfl⟩; exact x.2
  have hW_g_sub_B : W_dom_g ⊆ B_Ioo := fun w hw ↦ by
    have h1 := Set.mem_iInter.mp hw ⟨symOne m, Subtype.ext (symActFun_one hc₀ z₀_g.2.2)⟩
    rwa [Set.mem_preimage, show symActHomeomorph hc₀ (symOne m) w = w from
      Subtype.ext (symActFun_one hc₀ w.2.2)] at h1
  have hW_g_sub_K : W_dom_g ⊆ K_dom_g := fun w hw ↦ Set.mem_iInter.mpr fun h ↦ by
    rcases Set.mem_iInter.mp hw h with ⟨x, ⟨t, ht, rfl⟩, htx⟩
    exact ⟨e_D t, ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩, htx⟩
  have hW_g_sub_D : W_dom_g ⊆ D_m := hW_g_sub_K.trans hK_g_sub_D
  have hz₀_W_g : z₀_g ∈ W_dom_g := Set.mem_iInter.mpr fun h ↦ by
    rw [Set.mem_preimage, h.2]
    exact ⟨e_D ⟨φ₀, hφ₀_Ioo⟩, ⟨⟨φ₀, hφ₀_Ioo⟩, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  have hact_K_g (h : H_m) : (symActHomeomorph hc₀ h.1) '' K_dom_g = K_dom_g :=
    symAct_iInter_invariant hc₀ B_Icc h
  have hact_W_g (h : H_m) : (symActHomeomorph hc₀ h.1) '' W_dom_g = W_dom_g :=
    symAct_iInter_invariant hc₀ B_Ioo h
  let U_W_Z : Set (GaugeSlice k c₀) := ⋂ h : H_m, (symActHomeomorph hc₀ h.1) ⁻¹' O_Z
  have hUWZ_open : IsOpen U_W_Z :=
    isOpen_iInter_of_finite fun h ↦ hO_Z_open.preimage (symActHomeomorph hc₀ h.1).continuous
  have hW_g_eq_inter : W_dom_g = D_m ∩ (U₀_Z ∩ U_W_Z) := by
    ext w
    constructor
    · intro hw
      have hwB := hW_g_sub_B hw
      rw [hB_Ioo_eq] at hwB
      refine ⟨hwB.1, hK_g_sub_U₀ (hW_g_sub_K hw), Set.mem_iInter.mpr fun h ↦ ?_⟩
      have hwh := Set.mem_iInter.mp hw h
      rw [Set.mem_preimage, hB_Ioo_eq] at hwh
      exact hwh.2
    · rintro ⟨hwD, hwU₀, hwUW⟩
      refine Set.mem_iInter.mpr fun h ↦ ?_
      rw [Set.mem_preimage, hB_Ioo_eq]
      refine ⟨⟨(Set.mem_iInter.mp hwU₀ h).1, ?_⟩, Set.mem_iInter.mp hwUW h⟩
      exact symActFun_isWeightedSphericalDesign hc₀ h.1 hwD.2
  have hW_g_open_D : IsOpen ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' W_dom_g) := by
    rw [hW_g_eq_inter]
    have hpre : (Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' (D_m ∩ (U₀_Z ∩ U_W_Z)) =
        Subtype.val ⁻¹' (U₀_Z ∩ U_W_Z) := by
      ext x; simp
    rw [hpre]
    exact (hU₀_open.inter hUWZ_open).preimage continuous_subtype_val
  have hW_g_open_K : IsOpen ((Subtype.val : K_dom_g → GaugeSlice k c₀) ⁻¹' W_dom_g) := by
    have hpre : (Subtype.val : K_dom_g → GaugeSlice k c₀) ⁻¹' W_dom_g =
        Subtype.val ⁻¹' (U₀_Z ∩ U_W_Z) := by
      ext x
      constructor
      · intro hx; exact ((hW_g_eq_inter ▸ hx) : x.1 ∈ D_m ∩ (U₀_Z ∩ U_W_Z)).2
      · intro hx; change x.1 ∈ W_dom_g; rw [hW_g_eq_inter]; exact ⟨hK_g_sub_D x.2, hx⟩
    rw [hpre]
    exact (hU₀_open.inter hUWZ_open).preimage continuous_subtype_val
  let J_W_sub : Set (Set.Ioo (φ₀ - δ) (φ₀ + δ)) :=
    e_D ⁻¹' ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' W_dom_g)
  have hJW_sub_open : IsOpen J_W_sub := hW_g_open_D.preimage e_D.continuous
  let J_W : Set ℝ := (Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) '' J_W_sub
  have hJW_open : IsOpen J_W := isOpen_Ioo.isOpenMap_subtype_val _ hJW_sub_open
  have hφ₀_JW : φ₀ ∈ J_W := ⟨⟨φ₀, hφ₀_Ioo⟩, hz₀_W_g, rfl⟩
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.isOpen_iff.mp hJW_open φ₀ hφ₀_JW
  let δ₂ : ℝ := r₂ / 2
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hIcc₂_sub_JW : Set.Icc (φ₀ - δ₂) (φ₀ + δ₂) ⊆ J_W := fun t ht ↦
    hr₂_ball (Metric.mem_ball.mpr (by
      dsimp only [δ₂] at ht
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hr₂_pos]))
  let J_K_sub : Set (Set.Ioo (φ₀ - δ) (φ₀ + δ)) :=
    e_D ⁻¹' ((Subtype.val : D_m → GaugeSlice k c₀) ⁻¹' K_dom_g)
  let J_K : Set ℝ := (Subtype.val : Set.Ioo (φ₀ - δ) (φ₀ + δ) → ℝ) '' J_K_sub
  have hJK_Icc₂ : Set.Icc (φ₀ - δ₂) (φ₀ + δ₂) ⊆ J_K := by
    intro t ht
    rcases hIcc₂_sub_JW ht with ⟨s, hsW, rfl⟩
    exact ⟨s, hW_g_sub_K hsW, rfl⟩
  have hK_covDim : coveringDim K_dom_g = (1 : WithBot ℕ∞) := by
    rw [(gaugeSubsetHomeomorphReal e_D hK_g_sub_D).coveringDim_congr]
    exact coveringDim_subset_real_of_Icc (by linarith) hJK_Icc₂
  have hW_covDim : coveringDim W_dom_g = (1 : WithBot ℕ∞) := by
    rw [(gaugeSubsetHomeomorphReal e_D hW_g_sub_D).coveringDim_congr]
    exact coveringDim_subset_real_of_Icc (by linarith) hIcc₂_sub_JW
  let K_dom : Set (Fin (2 * (k + 1)) → ℂ) :=
    (Subtype.val : GaugeSlice k c₀ → Fin (2 * (k + 1)) → ℂ) '' K_dom_g
  let W_dom : Set (Fin (2 * (k + 1)) → ℂ) :=
    (Subtype.val : GaugeSlice k c₀ → Fin (2 * (k + 1)) → ℂ) '' W_dom_g
  have hK_comp : IsCompact K_dom := hK_g_comp.image continuous_subtype_val
  have hK_closed : IsClosed K_dom := hK_comp.isClosed
  have hz₀_W_dom : circleAngleConfig (θSol m φ₀) ∈ W_dom := ⟨z₀_g, hz₀_W_g, rfl⟩
  have hW_sub_K : W_dom ⊆ K_dom := Set.image_mono hW_g_sub_K
  have hK_prop : K_dom ⊆ {z ∈ W_cfg | IsWeightedSphericalDesign 1 k m z ∧ IsCollisionFree z ∧
      IsStrictlyConvexConfig z ∧ IsHomogeneousCentralConfig (2 * k) m z} := by
    rintro z ⟨w, hw, rfl⟩
    have hwD : w ∈ D_m := hK_g_sub_D hw
    obtain ⟨_, _, hcol, hconv, hcc⟩ := hexhaust m hmU w.1 hwD.1 hwD.2
    exact ⟨hwD.1, hwD.2, hcol, hconv, hcc⟩
  have h_nonCol_of_K {z : Fin (2 * (k + 1)) → ℂ} (hz : z ∈ K_dom) :
      z ∈ nonCollapsedConfigs (2 * (k + 1)) ℂ := by
    have hcol : IsCollisionFree z := (hK_prop hz).2.2.1
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hcol.ne (by simp)⟩
  let q := Quotient.mk (nonCollapsedWeightedSetoid (2 * (k + 1)) ℂ m)
  let M_K : Set (nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m) :=
    q '' {z : nonCollapsedConfigs (2 * (k + 1)) ℂ | z.1 ∈ K_dom}
  let M_W : Set (nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m) :=
    q '' {z : nonCollapsedConfigs (2 * (k + 1)) ℂ | z.1 ∈ W_dom}
  have hstab_iff : ∀ z₁ : nonCollapsedConfigs (2 * (k + 1)) ℂ, z₁.1 ∈ K_dom →
      ∀ z₂ : nonCollapsedConfigs (2 * (k + 1)) ℂ, z₂.1 ∈ K_dom →
        (q z₁ = q z₂ ↔ ∃ h : H_m, symActFun c₀ h.1 z₁.1 = z₂.1) := by
    rintro z₁ ⟨w₁, hw₁, hw₁_eq⟩ z₂ ⟨w₂, hw₂, hw₂_eq⟩
    have hw₁D : w₁ ∈ D_m := hK_g_sub_D hw₁
    have hw₂D : w₂ ∈ D_m := hK_g_sub_D hw₂
    rw [Quotient.eq]
    change IsWeightedSimilar m z₁.1 z₂.1 ↔ _
    rw [← hw₁_eq, ← hw₂_eq,
      isWeightedSimilar_gauge_iff (by omega : 1 ≤ k) hc₀ hM_pos hw₁D.2 hw₂D.2]
    constructor
    · rintro ⟨g, hg⟩
      by_cases hfix : symActHomeomorph hc₀ g z₀_g = z₀_g
      · exact ⟨⟨g, hfix⟩, congrArg Subtype.val hg⟩
      · exfalso
        have h1 : w₁ ∈ sepNhds g := Set.mem_iInter.mp (hU₀_sub_U₁ (hK_g_sub_U₀ hw₁)).2 g
        have h2 : w₂ ∈ sepNhds g := Set.mem_iInter.mp (hU₀_sub_U₁ (hK_g_sub_U₀ hw₂)).2 g
        exact hsep_disj g hfix h1 h2 hg
    · rintro ⟨h, hh⟩
      exact ⟨h.1, Subtype.ext hh⟩
  have hMK_eq : M_K = Set.range fun w : K_dom_g ↦
      q ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ := by
    ext y
    dsimp only [M_K]
    constructor
    · rintro ⟨z, ⟨w, hw, hw_eq⟩, rfl⟩
      refine ⟨⟨w, hw⟩, congrArg q (Subtype.ext hw_eq)⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩, ⟨w.1, w.2, rfl⟩, rfl⟩
  let f_K : K_dom_g → M_K := fun w ↦
    ⟨q ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩,
      ⟨⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩, ⟨w.1, w.2, rfl⟩, rfl⟩⟩
  have hfK_cont : Continuous f_K := by
    refine Continuous.subtype_mk (continuous_quotient_mk'.comp ?_) _
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hfK_surj : Function.Surjective f_K := by
    rintro ⟨y, z, ⟨w, hw, hw_eq⟩, rfl⟩
    refine ⟨⟨w, hw⟩, Subtype.ext (congrArg q (Subtype.ext hw_eq))⟩
  have : CompactSpace K_dom_g := isCompact_iff_compactSpace.mp hK_g_comp
  have : T2Space (nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m) :=
    t2Space_nonCollapsedWeightedModuli (2 * (k + 1)) m
  have : T2Space M_K := inferInstance
  have hMK_comp : IsCompact M_K := by
    have hcomp_univ : IsCompact (Set.univ : Set M_K) := by
      rw [← Set.range_eq_univ.mpr hfK_surj]
      exact isCompact_range hfK_cont
    simpa using hcomp_univ.image continuous_subtype_val
  have hMK_closed : IsClosed M_K := hMK_comp.isClosed
  have hMW_sub_MK : M_W ⊆ M_K := Set.image_mono fun z hz ↦ hW_sub_K hz
  have hfK_closed_map : IsClosedMap f_K := hfK_cont.isClosedMap
  have hfK_proper : IsProperMap f_K := hfK_cont.isProperMap
  have : MetrizableSpace (Fin (2 * (k + 1)) → ℂ) := inferInstance
  have : SecondCountableTopology K_dom_g := inferInstance
  have : T3Space K_dom_g := inferInstance
  have : MetrizableSpace K_dom_g := inferInstance
  have : MetacompactSpace K_dom_g := inferInstance
  have : T4Space K_dom_g := by
    let _ := TopologicalSpace.metrizableSpaceMetric K_dom_g; exact inferInstance
  have : MetrizableSpace M_K := hfK_proper.metrizableSpace hfK_surj
  have : ParacompactSpace M_K := inferInstance
  have : MetacompactSpace M_K := inferInstance
  have : T4Space M_K := by
    let _ := TopologicalSpace.metrizableSpaceMetric M_K; exact inferInstance
  have hfK_pre_MW : f_K ⁻¹' ((Subtype.val : M_K → nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m) ⁻¹'
      M_W) = ((Subtype.val : K_dom_g → GaugeSlice k c₀) ⁻¹' W_dom_g) := by
    ext w
    dsimp only [Set.mem_preimage, M_W]
    constructor
    · rintro ⟨z, ⟨w', hw', hw'_eq⟩, hz_eq⟩
      have h_eq : q ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ = q z := hz_eq.symm
      obtain ⟨h, hh⟩ := (hstab_iff ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ ⟨w.1, w.2, rfl⟩
        z ⟨w', hW_g_sub_K hw', hw'_eq⟩).mp h_eq
      have hh' : symActHomeomorph hc₀ h.1 w.1 = w' := Subtype.ext (hh.trans hw'_eq.symm)
      have hmem : symActHomeomorph hc₀ h.1 w.1 ∈ (symActHomeomorph hc₀ h.1) '' W_dom_g := by
        rw [hact_W_g h, hh']; exact hw'
      obtain ⟨u, huW, hu_eq⟩ := hmem
      change w.1 ∈ W_dom_g
      rw [← (symActHomeomorph hc₀ h.1).injective hu_eq]
      exact huW
    · intro hwW
      exact ⟨⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩, ⟨w.1, hwW, rfl⟩, rfl⟩
  have hMW_open_MK :
      IsOpen ((Subtype.val : M_K → nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m) ⁻¹' M_W) := by
    have hquot_K : Topology.IsQuotientMap f_K :=
      (isClosedQuotientMap_iff.mpr ⟨hfK_surj, hfK_cont, hfK_closed_map⟩).isQuotientMap
    rw [← hquot_K.isOpen_preimage, hfK_pre_MW]
    exact hW_g_open_K
  have hfK_fin : ∀ y : M_K, (f_K ⁻¹' {y}).Finite := fun y ↦ by
    obtain ⟨w₀, rfl⟩ := hfK_surj y
    let img : Set K_dom_g := Set.range fun h : H_m ↦
      ⟨symActHomeomorph hc₀ h.1 w₀.1, by
        have hmem : symActHomeomorph hc₀ h.1 w₀.1 ∈ (symActHomeomorph hc₀ h.1) '' K_dom_g :=
          ⟨w₀.1, w₀.2, rfl⟩
        rwa [hact_K_g h] at hmem⟩
    refine img.toFinite.subset fun w hw ↦ ?_
    have hq_eq : q ⟨w₀.1.1, h_nonCol_of_K ⟨w₀.1, w₀.2, rfl⟩⟩ =
        q ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ :=
      (congrArg Subtype.val hw).symm
    obtain ⟨h, hh⟩ := (hstab_iff ⟨w₀.1.1, h_nonCol_of_K ⟨w₀.1, w₀.2, rfl⟩⟩ ⟨w₀.1, w₀.2, rfl⟩
      ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ ⟨w.1, w.2, rfl⟩).mp hq_eq
    exact ⟨h, Subtype.ext (Subtype.ext hh)⟩
  have hfK_open : IsOpenMap f_K := by
    have hquot_K : Topology.IsQuotientMap f_K :=
      (isClosedQuotientMap_iff.mpr ⟨hfK_surj, hfK_cont, hfK_closed_map⟩).isQuotientMap
    intro O hO
    rw [← hquot_K.isOpen_preimage]
    obtain ⟨U_open, hU_open, hO_eq⟩ := isOpen_induced_iff.mp hO
    let U_sat : Set (GaugeSlice k c₀) := ⋃ h : H_m, (symActHomeomorph hc₀ h.1) '' U_open
    have hU_sat_open : IsOpen U_sat :=
      isOpen_iUnion fun h ↦ (symActHomeomorph hc₀ h.1).isOpenMap _ hU_open
    have hpre_O : f_K ⁻¹' (f_K '' O) = Subtype.val ⁻¹' U_sat := by
      ext w
      simp only [Set.mem_preimage, Set.mem_image, U_sat, Set.mem_iUnion]
      constructor
      · rintro ⟨z, hzO, hz_eq⟩
        have hq_eq : q ⟨z.1.1, h_nonCol_of_K ⟨z.1, z.2, rfl⟩⟩ =
            q ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ :=
          congrArg Subtype.val hz_eq
        obtain ⟨h, hh⟩ := (hstab_iff ⟨z.1.1, h_nonCol_of_K ⟨z.1, z.2, rfl⟩⟩ ⟨z.1, z.2, rfl⟩
          ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ ⟨w.1, w.2, rfl⟩).mp hq_eq
        exact ⟨h, z.1, (Set.ext_iff.mp hO_eq z).mpr hzO, Subtype.ext hh⟩
      · rintro ⟨h, z_val, hzU, hz_eq⟩
        have hzK : z_val ∈ K_dom_g := by
          have hw_in : w.1 ∈ (symActHomeomorph hc₀ h.1) '' K_dom_g := by
            rw [hact_K_g h]; exact w.2
          obtain ⟨u, huK, hu_eq⟩ := hw_in
          rwa [← (symActHomeomorph hc₀ h.1).injective (hu_eq.trans hz_eq.symm)]
        refine ⟨⟨z_val, hzK⟩, (Set.ext_iff.mp hO_eq ⟨z_val, hzK⟩).mp hzU, Subtype.ext ?_⟩
        exact (hstab_iff ⟨z_val.1, h_nonCol_of_K ⟨z_val, hzK, rfl⟩⟩ ⟨z_val, hzK, rfl⟩
          ⟨w.1.1, h_nonCol_of_K ⟨w.1, w.2, rfl⟩⟩ ⟨w.1, w.2, rfl⟩).mpr
          ⟨h, congrArg Subtype.val hz_eq⟩
    rw [hpre_O]
    exact hU_sat_open.preimage continuous_subtype_val
  have hMK_covDim : coveringDim M_K = (1 : WithBot ℕ∞) := by
    rw [← hfK_open.coveringDim_eq_of_finite_preimage hfK_cont hfK_surj hfK_fin]
    exact hK_covDim
  have hMK_locDim : localCoveringDim M_K = (1 : WithBot ℕ∞) := by
    rw [localCoveringDim_eq_coveringDim_of_paracompact]
    exact hMK_covDim
  let f_W : W_dom_g → M_W := fun w ↦
    ⟨q ⟨w.1.1, h_nonCol_of_K (hW_sub_K ⟨w.1, w.2, rfl⟩)⟩,
      ⟨⟨w.1.1, h_nonCol_of_K (hW_sub_K ⟨w.1, w.2, rfl⟩)⟩, ⟨w.1, w.2, rfl⟩, rfl⟩⟩
  have hfW_cont : Continuous f_W := by
    refine Continuous.subtype_mk (continuous_quotient_mk'.comp ?_) _
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hfW_surj : Function.Surjective f_W := by
    rintro ⟨y, z, ⟨w, hw, hw_eq⟩, rfl⟩
    refine ⟨⟨w, hw⟩, Subtype.ext (congrArg q (Subtype.ext hw_eq))⟩
  have hfW_fin : ∀ y : M_W, (f_W ⁻¹' {y}).Finite := fun y ↦ by
    let yK : M_K := ⟨y.1, hMW_sub_MK y.2⟩
    let inc : W_dom_g → K_dom_g := fun w ↦ ⟨w.1, hW_g_sub_K w.2⟩
    have hinc_inj : Function.Injective inc :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K_dom_g → _) h)
    exact (hfK_fin yK).preimage hinc_inj.injOn |>.subset fun w hw ↦
      Subtype.ext (congrArg (Subtype.val : M_W → _) hw)
  have hfW_open : IsOpenMap f_W := by
    intro O hO
    let inc : W_dom_g → K_dom_g := fun w ↦ ⟨w.1, hW_g_sub_K w.2⟩
    let O_K : Set K_dom_g := inc '' O
    have hOK_open : IsOpen O_K := by
      let heWK : W_dom_g ≃ₜ ((Subtype.val : K_dom_g → GaugeSlice k c₀) ⁻¹' W_dom_g) :=
        (Set.subtypePreimageHomeomorph hW_g_sub_K).symm
      let inc_sub : ((Subtype.val : K_dom_g → GaugeSlice k c₀) ⁻¹' W_dom_g) → K_dom_g :=
        Subtype.val
      have hO_sub_eq : O_K = inc_sub '' (heWK '' O) := by
        ext x
        constructor
        · rintro ⟨w, hwO, rfl⟩; exact ⟨heWK w, ⟨w, hwO, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hwO, rfl⟩, rfl⟩; exact ⟨w, hwO, rfl⟩
      rw [hO_sub_eq]
      exact hW_g_open_K.isOpenMap_subtype_val _ (heWK.isOpenMap _ hO)
    have hFK_O_open : IsOpen (f_K '' O_K) := hfK_open O_K hOK_open
    let toMK : M_W → M_K := fun y ↦ ⟨y.1, hMW_sub_MK y.2⟩
    have htoMK_cont : Continuous toMK := continuous_subtype_val.subtype_mk _
    have hpre_eq : toMK ⁻¹' (f_K '' O_K) = f_W '' O := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, O_K]
      constructor
      · rintro ⟨wK, ⟨wW, hwO, rfl⟩, hfw⟩
        have hfw' : (f_W wW).1 = y.1 := congrArg (Subtype.val : M_K → _) hfw
        exact ⟨wW, hwO, Subtype.ext hfw'⟩
      · rintro ⟨wW, hwO, hfw⟩
        have hfw' : (f_K (inc wW)).1 = (toMK y).1 := congrArg (Subtype.val : M_W → _) hfw
        exact ⟨inc wW, ⟨wW, hwO, rfl⟩, Subtype.ext hfw'⟩
    rw [← hpre_eq]
    exact hFK_O_open.preimage htoMK_cont
  have : MetrizableSpace W_dom_g := inferInstance
  have : MetacompactSpace W_dom_g := inferInstance
  have : T4Space W_dom_g := by
    let _ := TopologicalSpace.metrizableSpaceMetric W_dom_g; exact inferInstance
  have heMW_sub : M_W ≃ₜ
      ((Subtype.val : M_K → nonCollapsedWeightedModuli (2 * (k + 1)) ℂ m) ⁻¹' M_W) :=
    (Set.subtypePreimageHomeomorph hMW_sub_MK).symm
  have : MetrizableSpace M_W :=
    (Topology.IsEmbedding.subtypeVal.comp heMW_sub.isEmbedding).metrizableSpace
  have : ParacompactSpace M_W := inferInstance
  have : MetacompactSpace M_W := inferInstance
  have : T4Space M_W := by
    let _ := TopologicalSpace.metrizableSpaceMetric M_W; exact inferInstance
  have hMW_covDim : coveringDim M_W = (1 : WithBot ℕ∞) := by
    rw [← hfW_open.coveringDim_eq_of_finite_preimage hfW_cont hfW_surj hfW_fin]
    exact hW_covDim
  have hMW_locDim : localCoveringDim M_W = (1 : WithBot ℕ∞) := by
    rw [localCoveringDim_eq_coveringDim_of_paracompact]
    exact hMW_covDim
  have hMW_inf : M_W.Infinite := by
    by_contra hfin
    have : Finite M_W := (Set.not_infinite.mp hfin).to_subtype
    have : Nonempty M_W := ⟨f_W ⟨z₀_g, hz₀_W_g⟩⟩
    have h0 := coveringDim_eq_zero_of_finite_of_t1Space (X := M_W)
    rw [hMW_covDim] at h0
    exact absurd h0 (by simp)
  let U_param : Set (Fin (2 * (k + 1)) → ℂ) :=
    {z | z ⟨0, by omega⟩ ≠ 0 ∧ 0 < (relAngExpr k φ₀ c₀ z).re}
  let W_m_cfg : Set (Fin (2 * (k + 1)) → ℂ) :=
    W_cfg ∩ (U_param ∩ (relParam k φ₀ c₀) ⁻¹' J_W)
  have hWm_open : IsOpen W_m_cfg :=
    hW_cfg_open.inter ((continuousOn_relParam k φ₀ c₀).isOpen_inter_preimage
      (isOpen_relParamDomain k φ₀ c₀) hJW_open)
  have hWm_sub : W_m_cfg ⊆ W_cfg := fun _ h ↦ h.1
  have hz_base_Wm : circleAngleConfig (baseTwoNgonAngles k φ₀) ∈ W_m_cfg := by
    have hrel := relParam_eq_of_mem_Ioo hδ_le_half hφ₀_Ioo
      (hc₀ := show c₀ = Complex.exp ((θ₀ ⟨0, by omega⟩ : ℂ) * Complex.I) from rfl)
      (by simpa using baseTwoNgonAngles_apply_right k φ₀ ⟨0, by omega⟩)
      (z := circleAngleConfig (baseTwoNgonAngles k φ₀)) (u := 1)
      (fun j ↦ by simp [θ₀])
    exact ⟨hz₀_W_cfg, ⟨hrel.1, hrel.2.1⟩, by rw [Set.mem_preimage, hrel.2.2]; exact hφ₀_JW⟩
  have hz₀_Wm : circleAngleConfig (θSol m φ₀) ∈ W_m_cfg := by
    have hrel := relParam_eq_of_mem_Ioo hδ_le_half hφ₀_Ioo
      (hc₀ := show c₀ = Complex.exp ((θSol m φ₀ ⟨0, by omega⟩ : ℂ) * Complex.I) by
        rw [(hpointwise m hmU φ₀ hφ₀_Ioo).1])
      (hpointwise m hmU φ₀ hφ₀_Ioo).2.1
      (z := circleAngleConfig (θSol m φ₀)) (u := 1) (fun j ↦ by simp)
    exact ⟨(hpointwise m hmU φ₀ hφ₀_Ioo).2.2.1, ⟨hrel.1, hrel.2.1⟩,
      by rw [Set.mem_preimage, hrel.2.2]; exact hφ₀_JW⟩
  have hWm_des_prop : ∀ z ∈ W_m_cfg, IsWeightedSphericalDesign 1 k m z →
      IsCollisionFree z ∧ IsStrictlyConvexConfig z ∧ IsHomogeneousCentralConfig (2 * k) m z :=
    fun z hz hdes ↦ (hexhaust m hmU z hz.1 hdes).2.2
  have hMW_eq_Wm : M_W = q '' {z : nonCollapsedConfigs (2 * (k + 1)) ℂ |
      z.1 ∈ W_m_cfg ∧ IsWeightedSphericalDesign 1 k m z.1} := by
    ext y
    dsimp only [M_W]
    constructor
    · rintro ⟨z, ⟨w, hwW, hw_eq⟩, rfl⟩
      have hwD : w ∈ D_m := hW_g_sub_D hwW
      obtain ⟨t, ht⟩ := hD_m_eq ⟨w, hwD⟩
      have htw : z_g t = w := ht
      have hw_eq' : w.1 = z.1 := hw_eq
      have hrel := relParam_eq_of_mem_Ioo hδ_le_half t.2
        (hc₀ := show c₀ = Complex.exp ((θSol m t.1 ⟨0, by omega⟩ : ℂ) * Complex.I) by
          rw [(hpointwise m hmU t.1 t.2).1])
        (hpointwise m hmU t.1 t.2).2.1
        (z := z.1) (u := 1) (fun j ↦ by
          change z.1 j = ((1 : Circle) : ℂ) * (z_g t).1 j
          rw [Circle.coe_one, one_mul, htw, hw_eq'])
      have ht_JW : t.1 ∈ J_W := ⟨t, by
        change z_g t ∈ W_dom_g
        rw [htw]; exact hwW, rfl⟩
      exact ⟨z, ⟨⟨by rw [← hw_eq']; exact hwD.1, ⟨hrel.1, hrel.2.1⟩,
        by rw [Set.mem_preimage, hrel.2.2]; exact ht_JW⟩, by rw [← hw_eq']; exact hwD.2⟩, rfl⟩
    · rintro ⟨z, ⟨hzW, hz_des⟩, rfl⟩
      obtain ⟨⟨t, ht, u, hzu⟩, _, hcol_z, _, _⟩ := hexhaust m hmU z.1 hzW.1 hz_des
      have hrel := relParam_eq_of_mem_Ioo hδ_le_half ht
        (hc₀ := show c₀ = Complex.exp ((θSol m t ⟨0, by omega⟩ : ℂ) * Complex.I) by
          rw [(hpointwise m hmU t ht).1])
        (hpointwise m hmU t ht).2.1 hzu
      have ht_JW : t ∈ J_W := by
        have hmem := hzW.2.2
        rw [Set.mem_preimage, hrel.2.2] at hmem
        exact hmem
      rcases ht_JW with ⟨⟨t', ht'⟩, ht'W, ht'_eq⟩
      change t' = t at ht'_eq
      subst ht'_eq
      have hz_tW : (z_g ⟨t', ht'⟩) ∈ W_dom_g := ht'W
      let wNC : nonCollapsedConfigs (2 * (k + 1)) ℂ :=
        ⟨(z_g ⟨t', ht'⟩).1, h_nonCol_of_K (hW_sub_K ⟨z_g ⟨t', ht'⟩, hz_tW, rfl⟩)⟩
      have hsim : IsWeightedSimilar m wNC.1 z.1 := isWeightedSimilar_iff.mpr
        ⟨0, 1, rotation u, 1, zero_lt_one, fun _ ↦ rfl, fun j ↦ by
          rw [zero_add, one_smul, rotation_apply, Equiv.Perm.coe_one, id_eq]
          exact hzu j⟩
      exact ⟨wNC, ⟨z_g ⟨t', ht'⟩, hz_tW, rfl⟩, Quotient.sound hsim⟩
  refine ⟨H_m, hH_fin, fun h ↦ symActFun c₀ h.1, W_m_cfg, K_dom, W_dom, M_K, M_W,
    hWm_open, hWm_sub, hz_base_Wm, hz₀_Wm, hK_comp, hK_closed, hz₀_W_dom, hW_sub_K,
    hK_prop, hWm_des_prop, fun h ↦ ⟨congrArg Subtype.val h.2, ?_, ?_⟩,
    hstab_iff, hMK_comp, hMK_closed, hMW_sub_MK, hMW_open_MK, rfl, hMW_eq_Wm, rfl,
    hMK_covDim, hMK_locDim, hMW_covDim, hMW_locDim, hMW_inf⟩
  · calc symActFun c₀ h.1 '' K_dom
      _ = (Subtype.val : GaugeSlice k c₀ → Fin (2 * (k + 1)) → ℂ) ''
          ((symActHomeomorph hc₀ h.1) '' K_dom_g) := by
        ext z
        constructor
        · rintro ⟨_, ⟨w, hwK, rfl⟩, rfl⟩
          exact ⟨symActHomeomorph hc₀ h.1 w, ⟨w, hwK, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hwK, rfl⟩, rfl⟩
          exact ⟨w.1, ⟨w, hwK, rfl⟩, rfl⟩
      _ = K_dom := by rw [hact_K_g h]
  · calc symActFun c₀ h.1 '' W_dom
      _ = (Subtype.val : GaugeSlice k c₀ → Fin (2 * (k + 1)) → ℂ) ''
          ((symActHomeomorph hc₀ h.1) '' W_dom_g) := by
        ext z
        constructor
        · rintro ⟨_, ⟨w, hwW, rfl⟩, rfl⟩
          exact ⟨symActHomeomorph hc₀ h.1 w, ⟨w, hwW, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hwW, rfl⟩, rfl⟩
          exact ⟨w.1, ⟨w, hwW, rfl⟩, rfl⟩
      _ = W_dom := by rw [hact_W_g h]

end OpenMassModuliDimension

end Papers.arxiv_2610_04136
