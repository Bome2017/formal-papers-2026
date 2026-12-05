module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagata Acharya, "A Gauge Sign Rule for
   Quantum Rotor Networks", arXiv:2609.18969 (v1), https://arxiv.org/abs/2609.18969. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Arg
public import Papers.arxiv_2609_18969.SignRule

/-!
# Three Physical Realizations of the Loop-Flux Invariant

Formalizes Section 4 ("One invariant, three faces") and Section 4.1 ("A worked example
(triangular-lattice organics)", Eq. (6)) of Swagata Acharya, *A Gauge Sign Rule for Quantum
Rotor Networks* (`arXiv:2609.18969v1`).

## Main declarations

* `Papers.arxiv_2609_18969.SlaveRotorModel`: slave-rotor mean-field decomposition
  $c_{i\sigma} = e^{-i\theta_i} f_{i\sigma}$ of the Hubbard model with repulsion $U$, hopping
  $t_{ij}$, spinon bond order $Q^f_{ij} = \langle f_i^\dagger f_j \rangle$, and emergent $U(1)$
  gauge field $a_{ij}$ (Eq. (6)).
* `Papers.arxiv_2609_18969.SlaveRotorModel.toRotorNetwork`: effective charge-rotor network
  with $E_C = U/8$, $E_{ij} = t_{ij}|Q^f_{ij}|$, and $\theta^{\mathrm{eff}}_{ij} \equiv
  \arg Q^f_{ij} + a_{ij} \pmod{2\pi}$.
* `Papers.arxiv_2609_18969.SlaveRotorModel.isSignFree_iff_isFluxFree` and
  `isSignFree_of_uniform_real_pos`: sign-freeness of the charge sector governed by the
  effective loop flux (and vanishing of $W_\triangle$ for time-reversal-symmetric uniform spin
  liquids on $\kappa$-(BEDT-TTF)$_2X$).
* `Papers.arxiv_2609_18969.PlaquetteComplex` and `plaquetteBerryPhase`: compact $U(1)$
  lattice gauge theory plaquette Berry phase $W_p = \sum_{e \in \partial p} \theta_e \pmod{2\pi}$.
* `Papers.arxiv_2609_18969.RotorNetwork.classicalXYEnergy` and
  `exists_classicalXY_eq_unfrustrated_iff_isSignFree`: classical $XY$ / rotor-glass limit
  attaining its unfrustrated energy bound $-\sum_{\langle ij\rangle} E_{ij}$ if and only if
  the quantum rotor network is sign-free.

## Source correspondence

* `paper.tex` (Section 4 lines 315–363 and Section 4.1
  lines 364–403).
-/

@[expose] public section

namespace Papers.arxiv_2609_18969

open SimpleGraph

universe u

/-- Slave-rotor mean-field model of the Hubbard model on a graph `G` (Eq. (6)):
$H_\theta = \frac{U}{2} \sum_i \hat L_i^2 - \sum_{\langle ij\rangle} t_{ij} |Q^f_{ij}|
\cos(\theta_i - \theta_j - \theta^{\mathrm{eff}}_{ij})$. -/
@[ext]
structure SlaveRotorModel {V : Type u} (G : SimpleGraph V) where
  /-- On-site Hubbard interaction $U$. -/
  hubbardU : ℝ
  /-- Symmetric hopping amplitudes $t_{ij} = t_{ji}$. -/
  hopping : V → V → ℝ
  /-- Symmetry of hopping amplitudes: $t_{ij} = t_{ji}$. -/
  hopping_symm : ∀ u v : V, hopping u v = hopping v u
  /-- Positivity of hopping amplitudes $t_{ij} > 0$ on edges of `G`. -/
  hopping_pos : ∀ ⦃u v : V⦄, G.Adj u v → 0 < hopping u v
  /-- Spinon bond expectation values $Q^f_{ij} = \langle f_i^\dagger f_j \rangle$. -/
  spinonBond : V → V → ℂ
  /-- Hermiticity of spinon bond order: $Q^f_{ji} = \overline{Q^f_{ij}}$. -/
  spinonBond_herm : ∀ u v : V, spinonBond v u = star (spinonBond u v)
  /-- Non-vanishing of spinon bond order on edges of `G`. -/
  spinonBond_ne_zero : ∀ ⦃u v : V⦄, G.Adj u v → spinonBond u v ≠ 0
  /-- Emergent $U(1)$ gauge field $a_{ij}$ from the slave-rotor decomposition. -/
  emergentGauge : U1Connection G

namespace SlaveRotorModel

variable {V : Type u} {G : SimpleGraph V}

/-- Skew-symmetric branch-consistent representative of $\arg(Q_{uv})$ modulo $2\pi$,
antisymmetric under swapping $u$ and $v$ for every Hermitian matrix $Q_{vu} = \overline{Q_{uv}}$. -/
noncomputable def skewArg (Q : V → V → ℂ) (u v : V) : ℝ := by
  classical
  exact if u = v then 0
    else if WellOrderingRel u v then Complex.arg (Q u v)
    else -Complex.arg (Q v u)

private theorem skewArg_skew (Q : V → V → ℂ) (u v : V) :
    skewArg Q u v = -skewArg Q v u := by
  classical
  unfold skewArg
  by_cases huv : u = v
  · subst huv
    simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
    · have hnot : ¬WellOrderingRel v u := asymm hlt
      simp [hlt, hnot]
    · exact False.elim (huv rfl)
    · have hnot : ¬WellOrderingRel u v := asymm hgt
      simp [hgt, hnot]

private theorem skewArg_coe_angle {Q : V → V → ℂ}
    (hherm : ∀ u v : V, Q v u = star (Q u v)) {u v : V} (huv : u ≠ v) :
    (skewArg Q u v : Real.Angle) = (Complex.arg (Q u v) : Real.Angle) := by
  classical
  unfold skewArg
  simp only [huv, ↓reduceIte]
  split_ifs with hlt
  · rfl
  · rw [hherm v u, Complex.star_def, Complex.arg_conj]
    split_ifs with hpi
    · rw [hpi, Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
    · simp

/-- Effective compact $U(1)$ link connection $\theta^{\mathrm{eff}}_{ij} \equiv
\arg Q^f_{ij} + a_{ij} \pmod{2\pi}$ combining the spinon-bond phase and emergent gauge
field (Eq. (6)). -/
noncomputable def effectiveConnection (M : SlaveRotorModel G) : U1Connection G where
  phase u v := skewArg M.spinonBond u v + M.emergentGauge.phase u v
  skew u v := by
    rw [skewArg_skew M.spinonBond u v, M.emergentGauge.skew u v]
    ring

theorem effectiveConnection_phase_angle (M : SlaveRotorModel G) {u v : V} (hadj : G.Adj u v) :
    (M.effectiveConnection.phase u v : Real.Angle) =
      (Complex.arg (M.spinonBond u v) + M.emergentGauge.phase u v : Real.Angle) := by
  simp only [effectiveConnection, Real.Angle.coe_add, skewArg_coe_angle M.spinonBond_herm hadj.ne]

/-- Effective charge-rotor network associated with a slave-rotor Hubbard model (Eq. (6)),
with $E_C = U/8$ (so $4 E_C = U/2$), $E_{ij} = t_{ij} |Q^f_{ij}|$, and link phase
$\theta^{\mathrm{eff}}_{ij}$. -/
noncomputable def toRotorNetwork (M : SlaveRotorModel G) : RotorNetwork G where
  chargingEnergy := M.hubbardU / 8
  gateCharge _ := 0
  coupling u v := M.hopping u v * ‖M.spinonBond u v‖
  coupling_symm u v := by
    rw [M.hopping_symm u v, M.spinonBond_herm v u, norm_star]
  coupling_pos {u v} hadj :=
    mul_pos (M.hopping_pos hadj) (norm_pos_iff.mpr (M.spinonBond_ne_zero hadj))
  connection := M.effectiveConnection

/-- Simultaneous $U(1)$ slave-rotor gauge transformation
$Q^f_{ij} \mapsto e^{-i(\alpha_i - \alpha_j)} Q^f_{ij}$,
$a_{ij} \mapsto a_{ij} + \alpha_i - \alpha_j$ (lines 336–342). -/
noncomputable def gaugeTransform (M : SlaveRotorModel G) (α : V → ℝ) : SlaveRotorModel G where
  hubbardU := M.hubbardU
  hopping := M.hopping
  hopping_symm := M.hopping_symm
  hopping_pos := M.hopping_pos
  spinonBond u v :=
    Complex.exp (-Complex.I * ((α u : ℂ) - (α v : ℂ))) * M.spinonBond u v
  spinonBond_herm u v := by
    rw [M.spinonBond_herm u v, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul,
      map_neg, Complex.conj_I, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]
    congr 2
    ring
  spinonBond_ne_zero {u v} hadj :=
    mul_ne_zero (Complex.exp_ne_zero _) (M.spinonBond_ne_zero hadj)
  emergentGauge := M.emergentGauge.gaugeTransform α

/-- The charge-rotor sector of a slave-rotor Hubbard model is sign-free in the rotor charge basis
if and only if the effective connection $\theta^{\mathrm{eff}}$ has vanishing loop flux modulo
$2\pi$ on every cycle. -/
theorem isSignFree_iff_isFluxFree (M : SlaveRotorModel G) :
    M.toRotorNetwork.IsSignFree ↔ M.effectiveConnection.IsFluxFree :=
  RotorNetwork.gauge_sign_rule M.toRotorNetwork

/-- Per-triangle Wilson loop flux $W_\triangle = \theta^{\mathrm{eff}}_{uv} +
\theta^{\mathrm{eff}}_{vw} + \theta^{\mathrm{eff}}_{wu} \pmod{2\pi}$ on a triangle
$(u, v, w)$ of a triangulated lattice (Section 4.1, line 384). -/
noncomputable def triangleFlux (M : SlaveRotorModel G) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : Real.Angle :=
  M.effectiveConnection.loopFlux (.cons huv (.cons hvw (.cons hwu .nil)))

theorem triangleFlux_eq (M : SlaveRotorModel G) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    M.triangleFlux huv hvw hwu =
      (Complex.arg (M.spinonBond u v) + Complex.arg (M.spinonBond v w) +
        Complex.arg (M.spinonBond w u) +
        (M.emergentGauge.phase u v + M.emergentGauge.phase v w +
          M.emergentGauge.phase w u) : Real.Angle) := by
  simp only [triangleFlux, U1Connection.loopFlux_def, U1Connection.walkPhase_cons,
    U1Connection.walkPhase_nil, add_zero, Real.Angle.coe_add,
    effectiveConnection_phase_angle M huv, effectiveConnection_phase_angle M hvw,
    effectiveConnection_phase_angle M hwu]
  abel

/-- A time-reversal-symmetric uniform spin liquid ($Q^f_{ij} \in \mathbb{R}_{>0}$ and
$a_{ij} = 0$) carries zero flux on every cycle and has a sign-free charge sector
(Section 4.1, lines 385–386). -/
theorem isSignFree_of_uniform_real_pos (M : SlaveRotorModel G)
    (hreal : ∀ ⦃u v : V⦄, G.Adj u v → (M.spinonBond u v).im = 0 ∧ 0 < (M.spinonBond u v).re)
    (hgauge : M.emergentGauge = 0) :
    M.toRotorNetwork.IsSignFree := by
  rw [isSignFree_iff_isFluxFree]
  intro v c _
  have hedge : ∀ ⦃a b : V⦄, G.Adj a b → (M.effectiveConnection.phase a b : Real.Angle) = 0 := by
    intro a b hadj
    rw [effectiveConnection_phase_angle M hadj, hgauge, U1Connection.zero_phase,
      Real.Angle.coe_zero, add_zero]
    have harg : Complex.arg (M.spinonBond a b) = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨le_of_lt (hreal hadj).2, (hreal hadj).1⟩
    simp [harg]
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      (M.effectiveConnection.walkPhase p : Real.Angle) = 0 := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      simp [U1Connection.walkPhase_cons, hedge h, ih]
  exact hwalk c

end SlaveRotorModel

/-- A lattice 2-complex over a link-rotor graph `G`, indexing elementary plaquettes `P` with
boundary closed walks `boundary p` (Section 4, "Compact gauge theory and the $\theta$-term"). -/
structure PlaquetteComplex {V : Type u} (G : SimpleGraph V) where
  /-- Index type of elementary lattice plaquettes. -/
  P : Type*
  /-- Base vertex of each plaquette boundary walk. -/
  base : P → V
  /-- Oriented boundary closed walk $\partial p$ around each plaquette $p$. -/
  boundary : ∀ p : P, G.Walk (base p) (base p)

/-- Plaquette Berry phase $W_p = \sum_{e \in \partial p} \theta_e \pmod{2\pi}$ of a compact
$U(1)$ link-rotor connection (Section 4, lines 347–353). -/
noncomputable def plaquetteBerryPhase {V : Type u} {G : SimpleGraph V}
    (C : PlaquetteComplex G) (θ : U1Connection G) (p : C.P) : Real.Angle :=
  θ.loopFlux (C.boundary p)

@[simp]
theorem plaquetteBerryPhase_gaugeTransform {V : Type u} {G : SimpleGraph V}
    (C : PlaquetteComplex G) (θ : U1Connection G) (χ : V → ℝ) (p : C.P) :
    plaquetteBerryPhase C (θ.gaugeTransform χ) p = plaquetteBerryPhase C θ p :=
  U1Connection.loopFlux_gaugeTransform θ χ (C.boundary p)

/-- In compact $U(1)$ lattice gauge theory, if the link-rotor Hamiltonian is sign-free in the
electric-charge basis, every plaquette Berry phase vanishes modulo $2\pi$. -/
theorem isSignFree_imp_forall_plaquetteBerryPhase_zero {V : Type u} {G : SimpleGraph V}
    (C : PlaquetteComplex G) (R : RotorNetwork G) (hR : R.IsSignFree) (p : C.P) :
    plaquetteBerryPhase C R.connection p = 0 := by
  have hflux : R.connection.IsFluxFree := (RotorNetwork.gauge_sign_rule R).mp hR
  exact (U1Connection.isFluxFree_iff_forall_closed_walk R.connection).mp hflux (C.boundary p)

namespace RotorNetwork

variable {V : Type u} {G : SimpleGraph V}

/-- Classical $XY$ / frustrated continuous optimization energy
$E_{\mathrm{cl}}(\phi) = -\sum_{\langle ij\rangle \in \mathcal{E}} E_{ij}
\cos(\phi_i - \phi_j - \theta_{ij})$ obtained in the $E_C \to 0$ limit (Section 4,
"Frustrated continuous optimization", lines 355–362). -/
noncomputable def classicalXYEnergy [Fintype V] (R : RotorNetwork G) (φ : V → ℝ) : ℝ := by
  classical
  exact -(1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if G.Adj u v then R.coupling u v * Real.cos (φ u - φ v - R.connection.phase u v) else 0

/-- Unfrustrated classical $XY$ ground-state energy $-\sum_{\langle ij\rangle \in \mathcal{E}}
E_{ij}$ attained when all cosines equal $+1$. -/
noncomputable def unfrustratedXYEnergy [Fintype V] (R : RotorNetwork G) : ℝ := by
  classical
  exact -(1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if G.Adj u v then R.coupling u v else 0

/-- Lower bound $E_{\mathrm{cl}}(\phi) \ge -\sum_{\langle ij\rangle} E_{ij}$ for every phase
configuration $\phi$. -/
theorem unfrustratedXYEnergy_le [Fintype V] (R : RotorNetwork G) (φ : V → ℝ) :
    R.unfrustratedXYEnergy ≤ R.classicalXYEnergy φ := by
  classical
  simp only [unfrustratedXYEnergy, classicalXYEnergy]
  have hsum :
      (∑ u : V, ∑ v : V,
        if G.Adj u v then R.coupling u v * Real.cos (φ u - φ v - R.connection.phase u v) else 0) ≤
      (∑ u : V, ∑ v : V, if G.Adj u v then R.coupling u v else 0) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with hadj
    · nlinarith [R.coupling_pos hadj, Real.cos_le_one (φ u - φ v - R.connection.phase u v)]
    · exact le_rfl
  linarith

/-- **Unification of Classical Frustration and Quantum Sign Problem (Section 4, lines 355–362)**:
a frustrated $XY$ / rotor-glass network achieves its unfrustrated energy minimum
$-\sum_{\langle ij\rangle} E_{ij}$ if and only if the quantum rotor network is sign-free in the
charge basis (equivalently, every loop flux vanishes modulo $2\pi$). -/
theorem exists_classicalXY_eq_unfrustrated_iff_isSignFree [Fintype V] (R : RotorNetwork G) :
    (∃ φ : V → ℝ, R.classicalXYEnergy φ = R.unfrustratedXYEnergy) ↔ R.IsSignFree := by
  classical
  rw [gauge_sign_rule, U1Connection.isFluxFree_iff_exists_potential]
  have hcos_iff : ∀ x : ℝ, Real.cos x = 1 ↔ (x : Real.Angle) = 0 := by
    intro x
    simp [Real.cos_eq_one_iff, Real.Angle.coe_eq_zero_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun u v hadj ↦ ?_⟩
    have hdiff_zero :
        (∑ a : V, ∑ b : V,
          if G.Adj a b then
            R.coupling a b * (1 - Real.cos (φ a - φ b - R.connection.phase a b))
          else 0) = 0 := by
      have hterm_sub :
          (∑ a : V, ∑ b : V,
            if G.Adj a b then
              R.coupling a b * (1 - Real.cos (φ a - φ b - R.connection.phase a b))
            else 0) =
          (∑ a : V, ∑ b : V, if G.Adj a b then R.coupling a b else 0) -
          (∑ a : V, ∑ b : V,
            if G.Adj a b then
              R.coupling a b * Real.cos (φ a - φ b - R.connection.phase a b)
            else 0) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs
        · ring
        · ring
      simp only [classicalXYEnergy, unfrustratedXYEnergy] at hφ
      linarith
    have hnonneg : ∀ a ∈ (Finset.univ : Finset V),
        0 ≤ ∑ b : V,
          if G.Adj a b then
            R.coupling a b * (1 - Real.cos (φ a - φ b - R.connection.phase a b))
          else 0 := by
      intro a _
      refine Finset.sum_nonneg fun b _ ↦ ?_
      split_ifs with h
      · exact mul_nonneg (le_of_lt (R.coupling_pos h))
          (sub_nonneg.mpr (Real.cos_le_one _))
      · exact le_rfl
    have hu_sum := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero u (Finset.mem_univ u)
    have hnonneg_v : ∀ b ∈ (Finset.univ : Finset V),
        0 ≤ if G.Adj u b then
          R.coupling u b * (1 - Real.cos (φ u - φ b - R.connection.phase u b))
        else 0 := by
      intro b _
      split_ifs with h
      · exact mul_nonneg (le_of_lt (R.coupling_pos h))
          (sub_nonneg.mpr (Real.cos_le_one _))
      · exact le_rfl
    have huv := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_v).mp hu_sum v (Finset.mem_univ v)
    simp only [hadj, ↓reduceIte] at huv
    have hcos : Real.cos (φ u - φ v - R.connection.phase u v) = 1 := by
      rcases mul_eq_zero.mp huv with h0 | h0
      · exact False.elim ((ne_of_gt (R.coupling_pos hadj)) h0)
      · linarith
    have hang := (hcos_iff _).mp hcos
    simp only [Real.Angle.coe_sub, sub_eq_zero] at hang
    exact hang.symm
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    simp only [classicalXYEnergy, unfrustratedXYEnergy]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hadj
    · have hang : ((φ u - φ v - R.connection.phase u v : ℝ) : Real.Angle) = 0 := by
        simp only [Real.Angle.coe_sub, sub_eq_zero]
        exact (hφ hadj).symm
      rw [(hcos_iff _).mpr hang, mul_one]
    · rfl

end RotorNetwork

end Papers.arxiv_2609_18969
