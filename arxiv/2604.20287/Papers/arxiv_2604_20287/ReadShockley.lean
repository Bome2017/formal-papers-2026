module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_2604_20287.Admissibility
public import Papers.arxiv_2604_20287.Energy

/-!
# Read--Shockley Formula and Piecewise-Constant Upper Bound for General 2D Bravais Lattices

This module combines the admissibility proof (`Admissibility.lean`) and energy estimates
(`Energy.lean`) into the main theorems of Scardia--Tolotti (`arXiv:2604.20287`, Eqs. (4), (5),
and (23)):

- `IsPiecewiseConstantOn` and `isPiecewiseConstantOn_dislocationStrainGen`: the explicit strain
  field `\beta` takes only finitely many matrix values on measurable pieces covering `\Omega`,
  placing `(\beta, S)` in the piecewise-constant admissible class of Eq. (5) (`\label{pc-beta}`).
- `exists_admissible_readShockley_bound_oriented`: for an oriented Bravais lattice basis
  `b_1 = (\cos\varphi, \sin\varphi)`, `b_2 = (\cos\eta, \sin\eta)` (`\sin\varphi > 0`,
  `\sin\eta < 0`, `\sin(\varphi - \eta) > 0`), produces an admissible piecewise-constant
  competitor `(\beta, S) \in \mathcal{C}_\varepsilon(\Omega)` satisfying Eq. (23)
  (`\label{eq:estimate-energy}`).
- `exists_admissible_bravais_lauteri_luckhaus_bound`: for any general two-dimensional Bravais
  lattice `\mathcal{B} = \mathrm{span}_{\mathbb{Z}}\{u_1, u_2\}` (`e_1 \notin \{u_1, u_2\}`),
  constructs an admissible piecewise-constant competitor `(\beta, S)` achieving the
  Lauteri--Luckhaus / Read--Shockley upper bound `C \varepsilon\theta(|\log\theta| + 1)` of
  Eqs. (4) and (5).
- `intended_domain_joint_witness`: concrete verification on the hexagonal lattice from Figure 3
  (`b_1 = (\cos(\pi/6), \sin(\pi/6))`, `b_2 = (\cos(-\pi/3), \sin(-\pi/3))`) showing that all
  admissibility, piecewise-constancy, energy, and non-triviality (`S \neq \emptyset`) properties
  hold simultaneously.
-/

open MeasureTheory Set

@[expose] public section

namespace Papers.arxiv_2604_20287

/-! ### Piecewise-Constant Strain Fields (Eq. (5) / `\label{pc-beta}`) -/

/-- A matrix field `\beta : \mathbb{R}^2 \to \mathbb{R}^{2 \times 2}` is piecewise constant on
`U \subset \mathbb{R}^2` if `U` is covered by finitely many measurable sets on each of which
`\beta` is constant. -/
def IsPiecewiseConstantOn (U : Set (EuclideanSpace ℝ (Fin 2)))
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set (EuclideanSpace ℝ (Fin 2)))
    (M : Fin n → Matrix (Fin 2) (Fin 2) ℝ),
    (∀ i, MeasurableSet (P i)) ∧ U ⊆ ⋃ i, P i ∧ ∀ i, ∀ x ∈ P i, β x = M i

theorem isPiecewiseConstantOn_iff (U : Set (EuclideanSpace ℝ (Fin 2)))
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    IsPiecewiseConstantOn U β ↔
      ∃ (n : ℕ) (P : Fin n → Set (EuclideanSpace ℝ (Fin 2)))
        (M : Fin n → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i, MeasurableSet (P i)) ∧ U ⊆ ⋃ i, P i ∧ ∀ i, ∀ x ∈ P i, β x = M i :=
  Iff.rfl

private lemma measurableSet_dislocationStrainGen_eq (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    MeasurableSet {x | dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = M} := by
  have heq :
      {x | dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = M} =
        (({x | dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x 0 0 = M 0 0} ∩
          {x | dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x 0 1 = M 0 1}) ∩
         {x | dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x 1 0 = M 1 0}) ∩
        {x | dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x 1 1 = M 1 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h; simp [h]
    · rintro ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
      ext r c
      fin_cases r <;> fin_cases c <;> assumption
  rw [heq]
  exact
    (((measurable_dislocationStrainGen_entry 0 0 L τ lam eps θ r₁ r₂ b₁ b₂)
        (measurableSet_singleton _)).inter
      ((measurable_dislocationStrainGen_entry 0 1 L τ lam eps θ r₁ r₂ b₁ b₂)
        (measurableSet_singleton _))).inter
      ((measurable_dislocationStrainGen_entry 1 0 L τ lam eps θ r₁ r₂ b₁ b₂)
        (measurableSet_singleton _)) |>.inter
    ((measurable_dislocationStrainGen_entry 1 1 L τ lam eps θ r₁ r₂ b₁ b₂)
      (measurableSet_singleton _))

private lemma strainSquare_mem_finite_set (i : Fin 2) (θ τ eps r₀ : ℝ) (nBar N k : ℕ)
    (hk : k ≤ N) (b x : EuclideanSpace ℝ (Fin 2)) :
    let vals : Finset (Matrix (Fin 2) (Fin 2) ℝ) :=
      {1, rotMat (grainAngle i θ)} ∪
        (Finset.Iic N).biUnion fun j ↦
          (Finset.Iic (max 1 nBar)).biUnion fun n ↦
            {gradDeltaA i θ τ eps (dyadicRadius r₀ (n - 1)) (dyadicRadius r₀ n) b
              (transVec i (dyadicRadius r₀ nBar) j) j,
             gradDeltaB i θ τ eps (dyadicRadius r₀ (n - 1)) (dyadicRadius r₀ n) b
              (transVec i (dyadicRadius r₀ nBar) j) j}
    strainSquare i θ τ eps r₀ nBar k b x ∈ vals := by
  intro vals
  rw [strainSquare_eval]
  dsimp only
  set m := dyadicShellIndex r₀ nBar (sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0)
  have hm_mem : m ∈ Finset.Iic (max 1 nBar) := by
    rw [Finset.mem_Iic]
    change max 1 (min (Nat.floor (Real.logb 2
      (sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 / r₀)) + 1) nBar) ≤ max 1 nBar
    exact max_le (Nat.le_max_left 1 nBar)
      (le_trans (Nat.min_le_right _ _) (Nat.le_max_right 1 nBar))
  split_ifs with hcore hneg htop hbot hdiag
  · exact Finset.mem_union_left _ (by simp)
  · exact Finset.mem_union_left _ (by simp)
  · exact Finset.mem_union_left _ (by simp)
  · exact Finset.mem_union_left _ (by simp)
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Iic.mpr hk,
        Finset.mem_biUnion.mpr ⟨m, hm_mem, by simp⟩⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Iic.mpr hk,
        Finset.mem_biUnion.mpr ⟨m, hm_mem, by simp⟩⟩)

/-- The constructed strain `dislocationStrainGen` is piecewise constant on any domain
`U \subset \mathbb{R}^2` (Eq. (5) / `\label{pc-beta}` of `arXiv:2604.20287`). -/
theorem isPiecewiseConstantOn_dislocationStrainGen (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPiecewiseConstantOn U (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂) := by
  let r₀₁ := adjCoreRadiusOf r₁ lam eps
  let nBar₁ := dyadicDepthOf r₁ lam eps
  let N₁ := stripCount L r₁
  let r₀₂ := adjCoreRadiusOf r₂ lam eps
  let nBar₂ := dyadicDepthOf r₂ lam eps
  let N₂ := stripCount L r₂
  let vals : Finset (Matrix (Fin 2) (Fin 2) ℝ) :=
    {rotMat (-θ), rotMat θ} ∪
      ({1, rotMat (grainAngle 0 θ)} ∪
        (Finset.Iic N₁).biUnion fun j ↦
          (Finset.Iic (max 1 nBar₁)).biUnion fun n ↦
            {gradDeltaA 0 θ τ eps (dyadicRadius r₀₁ (n - 1)) (dyadicRadius r₀₁ n) b₁
              (transVec 0 (dyadicRadius r₀₁ nBar₁) j) j,
             gradDeltaB 0 θ τ eps (dyadicRadius r₀₁ (n - 1)) (dyadicRadius r₀₁ n) b₁
              (transVec 0 (dyadicRadius r₀₁ nBar₁) j) j}) ∪
      ({1, rotMat (grainAngle 1 θ)} ∪
        (Finset.Iic N₂).biUnion fun j ↦
          (Finset.Iic (max 1 nBar₂)).biUnion fun n ↦
            {gradDeltaA 1 θ τ eps (dyadicRadius r₀₂ (n - 1)) (dyadicRadius r₀₂ n) b₂
              (transVec 1 (dyadicRadius r₀₂ nBar₂) j) j,
             gradDeltaB 1 θ τ eps (dyadicRadius r₀₂ (n - 1)) (dyadicRadius r₀₂ n) b₂
              (transVec 1 (dyadicRadius r₀₂ nBar₂) j) j})
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 2),
      dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x ∈ vals := by
    intro x
    rw [dislocationStrainGen_eval]
    split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (strainSquare_mem_finite_set 0 θ τ eps r₀₁ nBar₁ N₁ _
          (le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)) b₁ x))
    · exact Finset.mem_union_right _
        (strainSquare_mem_finite_set 1 θ τ eps r₀₂ nBar₂ N₂ _
          (le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)) b₂ x)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  let e := vals.equivFin
  refine ⟨vals.card,
    fun i ↦ {x | dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x = (e.symm i).1},
    fun i ↦ (e.symm i).1,
    fun i ↦ measurableSet_dislocationStrainGen_eq L τ lam eps θ r₁ r₂ b₁ b₂ _,
    fun x _ ↦ ?_,
    fun _ _ hx ↦ hx⟩
  rw [Set.mem_iUnion]
  exact ⟨e ⟨dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x, hmem x⟩, by simp⟩

/-! ### Oriented Bravais Lattice Read--Shockley Theorem (Eq. (23)) -/

/-- Main constructive Read--Shockley upper bound for an oriented Bravais lattice basis
`b_1 = (\cos\varphi, \sin\varphi)`, `b_2 = (\cos\eta, \sin\eta)` (`\sin\varphi > 0`,
`\sin\eta < 0`, `\sin(\varphi - \eta) > 0`): produces an admissible, piecewise-constant pair
`(\beta, S) \in \mathcal{C}_\varepsilon(\Omega)` satisfying Eq. (23) (`\label{eq:estimate-energy}`).
-/
theorem exists_admissible_readShockley_bound_oriented {L l τ lam eps θ φ η : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps)
    (hsinθ : 0 < Real.sin θ) (hsin_diff : 0 < Real.sin (φ - η))
    (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0)
    (hle₁ : 2 * lam * eps ≤ rTarget τ eps θ φ η 0)
    (hle₂ : 2 * lam * eps ≤ rTarget τ eps θ φ η 1)
    (hr₁L : rTarget τ eps θ φ η 0 < L) (hr₂L : rTarget τ eps θ φ η 1 < L)
    (hl₁ : l < L - 2 * rTarget τ eps θ φ η 0)
    (hl₂ : l < L - 2 * rTarget τ eps θ φ η 1) :
    ∃ (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (S : Set (EuclideanSpace ℝ (Fin 2))),
      IsAdmissible L l τ lam eps θ (unitDir φ) (unitDir η) β S ∧
      IsPiecewiseConstantOn (crystalDomain L) β ∧
      dislocationEnergy L τ lam eps β S ≤
        288 * eps * L * readShockleyE0 τ φ η * Real.sin θ *
          (readShockleyA τ lam φ η - Real.logb 2 (Real.sin θ)) := by
  refine ⟨dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η),
    singularSet L τ lam eps θ φ η,
    isAdmissible_dislocationStrain hL hτ hlam heps hsinθ hsin_diff hsinφ hsinη
      hle₁ hle₂ hr₁L hr₂L hl₁ hl₂,
    ?_,
    dislocationEnergy_le hτ hlam heps hsinθ hsin_diff hsinφ hsinη
      hle₁ hle₂ (le_of_lt hr₁L) (le_of_lt hr₂L)⟩
  have hβ_eq : dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η) =
      dislocationStrainGen L τ lam eps θ
        (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) (unitDir φ) (unitDir η) :=
    funext fun x ↦ dislocationStrain_def _ _ _ _ _ _ _ _ _ x
  rw [hβ_eq]
  exact isPiecewiseConstantOn_dislocationStrainGen L τ lam eps θ
    (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) (unitDir φ) (unitDir η) (crystalDomain L)

/-! ### General 2D Bravais Lattice Lauteri--Luckhaus Scaling Theorem (Eqs. (4) & (5)) -/

private lemma hasQuantizedCirculation_congr_lattice {L τ lam eps : ℝ}
    {u₁ u₂ b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hlat : bravaisLattice b₁ b₂ = bravaisLattice u₁ u₂)
    {β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hcirc : HasQuantizedCirculation L τ lam eps b₁ b₂ β S) :
    HasQuantizedCirculation L τ lam eps u₁ u₂ β S := by
  intro γ hγ
  obtain ⟨z₁, z₂, hz⟩ := hcirc γ hγ
  have hmem : z₁ • b₁ + z₂ • b₂ ∈ bravaisLattice b₁ b₂ :=
    mem_bravaisLattice_iff.mpr ⟨z₁, z₂, rfl⟩
  rw [hlat, mem_bravaisLattice_iff] at hmem
  obtain ⟨w₁, w₂, hw⟩ := hmem
  exact ⟨w₁, w₂, by rw [hz, hw]⟩

private lemma isAdmissible_congr_lattice {L l τ lam eps θ : ℝ}
    {u₁ u₂ b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hlat : bravaisLattice b₁ b₂ = bravaisLattice u₁ u₂)
    {β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hadm : IsAdmissible L l τ lam eps θ b₁ b₂ β S) :
    IsAdmissible L l τ lam eps θ u₁ u₂ β S :=
  ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1,
   hasQuantizedCirculation_congr_lattice hlat hadm.2.2.2.2.1, hadm.2.2.2.2.2⟩

private lemma neg_logb_two_sin_le {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    -Real.logb 2 (Real.sin θ) ≤
      ((|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1) := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθpi, Real.pi_pos])
  have hjordan : (2 / Real.pi) * θ ≤ Real.sin θ :=
    Real.mul_le_sin (le_of_lt hθ0) (le_of_lt hθpi)
  have hlog_le : Real.log ((2 / Real.pi) * θ) ≤ Real.log (Real.sin θ) :=
    Real.log_le_log (by positivity) hjordan
  have hlog_mul : Real.log ((2 / Real.pi) * θ) = Real.log (2 / Real.pi) + Real.log θ :=
    Real.log_mul (by positivity) (ne_of_gt hθ0)
  have hneg_log : -Real.log (Real.sin θ) ≤ (|Real.log (2 / Real.pi)| + 1) * (|Real.log θ| + 1) := by
    have h1 : -Real.log (Real.sin θ) ≤ |Real.log (2 / Real.pi)| + |Real.log θ| := by
      linarith [neg_le_abs (Real.log (2 / Real.pi)), neg_le_abs (Real.log θ)]
    have h2 : 0 ≤ |Real.log (2 / Real.pi)| * |Real.log θ| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, ← neg_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hneg_log (le_of_lt hlog2_pos)

/-- Main theorem of Scardia--Tolotti (`arXiv:2604.20287`, Eqs. (4) `\label{aim:LL}` and (5)
`\label{pc-beta}`): for any two-dimensional Bravais lattice
`\mathcal{B} = \mathrm{span}_{\mathbb{Z}}\{u_1, u_2\}` (`\|u_1\| = \|u_2\| = 1`, linearly
independent, `u_1, u_2 \neq \pm e_1`), there exists an oriented basis `(b_1, b_2)`
(`b_1 = (\cos\varphi, \sin\varphi)`, `b_2 = (\cos\eta, \sin\eta)`) generating `\mathcal{B}` and
a lattice-dependent constant `C > 0` (independent of `\varepsilon` and `\theta`) such that for
every small misorientation angle `\theta \in (0, \pi/2)` and every `\varepsilon > 0` in the
scale-separation regime `2\lambda\varepsilon \le r_i` and `l < L - 2 r_i`, there exists an
admissible piecewise-constant pair `(\beta, S) \in \mathcal{C}_\varepsilon(\Omega)` satisfying
`\mathcal{F}_\varepsilon(\beta, S) \le C \varepsilon\theta (|\log\theta| + 1)`. -/
theorem exists_admissible_bravais_lauteri_luckhaus_bound {L l τ lam : ℝ}
    (hL : 0 < L) (hl : 0 ≤ l) (hτ : 0 < τ) (hlam : 0 < lam)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu : IsBravaisGenerators u₁ u₂)
    (hu₁_y : u₁ 1 ≠ 0) (hu₂_y : u₂ 1 ≠ 0) :
    ∃ (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (φ η C : ℝ),
      bravaisLattice b₁ b₂ = bravaisLattice u₁ u₂ ∧
      IsBravaisGenerators b₁ b₂ ∧
      b₁ = unitDir φ ∧ b₂ = unitDir η ∧
      0 < Real.sin (φ - η) ∧ 0 < Real.sin φ ∧ Real.sin η < 0 ∧ 0 < C ∧
      ∀ {eps θ : ℝ}, 0 < eps → 0 < θ → θ < Real.pi / 2 →
        2 * lam * eps ≤ rTarget τ eps θ φ η 0 →
        2 * lam * eps ≤ rTarget τ eps θ φ η 1 →
        l < L - 2 * rTarget τ eps θ φ η 0 →
        l < L - 2 * rTarget τ eps θ φ η 1 →
        ∃ (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
          (S : Set (EuclideanSpace ℝ (Fin 2))),
          IsAdmissible L l τ lam eps θ u₁ u₂ β S ∧
          IsPiecewiseConstantOn (crystalDomain L) β ∧
          dislocationEnergy L τ lam eps β S ≤ C * eps * θ * (|Real.log θ| + 1) := by
  obtain ⟨b₁, b₂, φ, η, hlat, hgen_b, hb₁, hb₂, hsd, hsφ, hsη⟩ :=
    exists_oriented_lattice_basis hu hu₁_y hu₂_y
  let E₀ := readShockleyE0 τ φ η
  let A := readShockleyA τ lam φ η
  let C := 288 * L * E₀ * (|A| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2)
  have hE₀_pos : 0 < E₀ := readShockleyE0_pos hτ hsd hsφ hsη
  have hC_pos : 0 < C := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hbr : 0 < |A| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2 := by positivity
    dsimp [C]
    positivity
  refine ⟨b₁, b₂, φ, η, C, hlat, hgen_b, hb₁, hb₂, hsd, hsφ, hsη, hC_pos,
    fun {eps θ} heps hθ0 hθpi hle₁ hle₂ hl₁ hl₂ ↦ ?_⟩
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθpi, Real.pi_pos])
  have hr₁_pos : 0 < rTarget τ eps θ φ η 0 := by
    have hcore : 0 < 2 * lam * eps := by positivity
    linarith
  have hr₂_pos : 0 < rTarget τ eps θ φ η 1 := by
    have hcore : 0 < 2 * lam * eps := by positivity
    linarith
  have hr₁L : rTarget τ eps θ φ η 0 < L := by linarith
  have hr₂L : rTarget τ eps θ φ η 1 < L := by linarith
  obtain ⟨β, S, hadm, hpc, hen⟩ :=
    exists_admissible_readShockley_bound_oriented hL hτ hlam heps
      hsinθ_pos hsd hsφ hsη hle₁ hle₂ hr₁L hr₂L hl₁ hl₂
  rw [← hb₁, ← hb₂] at hadm
  refine ⟨β, S, isAdmissible_congr_lattice hlat hadm, hpc, ?_⟩
  have hlog_bound := neg_logb_two_sin_le hθ0 hθpi
  have hA_bound : A ≤ |A| * (|Real.log θ| + 1) := by
    have h1 : A ≤ |A| := le_abs_self _
    have h2 : 0 ≤ |A| * |Real.log θ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hbracket :
      A - Real.logb 2 (Real.sin θ) ≤
        (|A| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1) := by
    linarith
  have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le (le_of_lt hθ0)
  have hfac1 : 0 ≤ 288 * eps * L * E₀ := by positivity
  have hfac2 :
      0 ≤ (|A| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  calc
    dislocationEnergy L τ lam eps β S
        ≤ 288 * eps * L * E₀ * Real.sin θ * (A - Real.logb 2 (Real.sin θ)) := hen
    _ ≤ 288 * eps * L * E₀ * Real.sin θ *
          ((|A| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1)) := by
          gcongr
    _ ≤ 288 * eps * L * E₀ * θ *
          ((|A| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1)) := by
          gcongr
    _ = C * eps * θ * (|Real.log θ| + 1) := by
          dsimp [C]
          ring

private lemma bravaisLattice_e₁_le_of_y_eq_zero {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : IsBravaisGenerators u₁ u₂) (hy : u₁ 1 = 0 ∨ u₂ 1 = 0) :
    bravaisLattice e₁ e₁ ≤ bravaisLattice u₁ u₂ := by
  have hunit_e₁ : ∀ {u : EuclideanSpace ℝ (Fin 2)},
      ‖u‖ = 1 → u 1 = 0 → u ∈ bravaisLattice u₁ u₂ → e₁ ∈ bravaisLattice u₁ u₂ := by
    intro u hnu hu1 humem
    have hsq : (u 0) ^ 2 = 1 := by
      have hn : ‖u‖ ^ 2 = 1 := by rw [hnu, one_pow]
      rw [norm_sq_vec, hu1] at hn
      linarith
    rcases sq_eq_one_iff.mp hsq with h0 | h0
    · have hueq : u = e₁ := by ext <;> simp [h0, hu1]
      rwa [← hueq]
    · have hueq : u = -e₁ := by ext <;> simp [h0, hu1]
      rw [hueq] at humem
      simpa using Submodule.neg_mem (bravaisLattice u₁ u₂) humem
  have he₁_mem : e₁ ∈ bravaisLattice u₁ u₂ := by
    rcases hy with hy1 | hy2
    · exact hunit_e₁ hu.1 hy1 (Submodule.subset_span (by simp))
    · exact hunit_e₁ hu.2.1 hy2 (Submodule.subset_span (by simp))
  intro x hx
  rw [mem_bravaisLattice_iff] at hx
  rcases hx with ⟨z₁, z₂, rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ z₁ he₁_mem) (Submodule.smul_mem _ z₂ he₁_mem)

private lemma isAdmissible_of_le_lattice {L l τ lam eps θ : ℝ}
    {u₁ u₂ b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hlat : bravaisLattice b₁ b₂ ≤ bravaisLattice u₁ u₂)
    {β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hadm : IsAdmissible L l τ lam eps θ b₁ b₂ β S) :
    IsAdmissible L l τ lam eps θ u₁ u₂ β S := by
  refine ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, fun γ hγ ↦ ?_, hadm.2.2.2.2.2⟩
  obtain ⟨z₁, z₂, hz⟩ := hadm.2.2.2.2.1 γ hγ
  have hmem : z₁ • b₁ + z₂ • b₂ ∈ bravaisLattice u₁ u₂ :=
    hlat (mem_bravaisLattice_iff.mpr ⟨z₁, z₂, rfl⟩)
  rw [mem_bravaisLattice_iff] at hmem
  obtain ⟨w₁, w₂, hw⟩ := hmem
  exact ⟨w₁, w₂, by rw [hz, hw]⟩

/-- Unrestricted Lauteri--Luckhaus / Read--Shockley scaling theorem (Eqs. (4) `\label{aim:LL}` and
(5) `\label{pc-beta}` of `arXiv:2604.20287`) for **every** two-dimensional Bravais lattice
`\mathcal{B} = \mathrm{span}_{\mathbb{Z}}\{u_1, u_2\}`, including lattices with a horizontal unit
generator such as `\mathcal{B} = \mathbb{Z}^2` (handled via Remark 3). -/
theorem exists_admissible_any_bravais_lauteri_luckhaus_bound {L l τ lam : ℝ}
    (hL : 0 < L) (hl : 0 ≤ l) (hτ : 0 < τ) (hlam : 0 < lam)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu : IsBravaisGenerators u₁ u₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {eps θ : ℝ}, 0 < eps → 0 < θ → θ < Real.pi / 2 →
        (∀ (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (φ η : ℝ),
          bravaisLattice b₁ b₂ = bravaisLattice u₁ u₂ →
          b₁ = unitDir φ → b₂ = unitDir η →
          0 < Real.sin (φ - η) → 0 < Real.sin φ → Real.sin η < 0 →
          2 * lam * eps ≤ rTarget τ eps θ φ η 0 ∧
          2 * lam * eps ≤ rTarget τ eps θ φ η 1 ∧
          l < L - 2 * rTarget τ eps θ φ η 0 ∧
          l < L - 2 * rTarget τ eps θ φ η 1) →
        (u₁ 1 = 0 ∨ u₂ 1 = 0 →
          2 * lam * eps ≤ τ * eps / (2 * Real.sin θ) ∧
          l < L - 2 * (τ * eps / (2 * Real.sin θ))) →
        ∃ (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
          (S : Set (EuclideanSpace ℝ (Fin 2))),
          IsAdmissible L l τ lam eps θ u₁ u₂ β S ∧
          IsPiecewiseConstantOn (crystalDomain L) β ∧
          dislocationEnergy L τ lam eps β S ≤ C * eps * θ * (|Real.log θ| + 1) := by
  by_cases hor : u₁ 1 = 0 ∨ u₂ 1 = 0
  · let A₀ := 1 + Real.logb 2 (τ / (2 * lam))
    let C := 288 * L * τ * (|A₀| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2)
    have hC_pos : 0 < C := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hbr : 0 < |A₀| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2 := by positivity
      dsimp [C]; positivity
    refine ⟨C, hC_pos, fun {eps θ} heps hθ0 hθpi _ hrem3 ↦ ?_⟩
    obtain ⟨hle, hl_bound⟩ := hrem3 hor
    have hsinθ_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθpi, Real.pi_pos])
    let r := τ * eps / (2 * Real.sin θ)
    have hr_pos : 0 < r := by
      have hcore : 0 < 2 * lam * eps := by positivity
      linarith
    have hrL : r < L := by linarith
    have hadm0 := isAdmissible_remark3 hL hτ hlam heps hsinθ_pos hle hrL hl_bound
    have hadm := isAdmissible_of_le_lattice (bravaisLattice_e₁_le_of_y_eq_zero hu hor) hadm0
    have hpc := isPiecewiseConstantOn_dislocationStrainGen L τ lam eps θ r r e₁ e₁ (crystalDomain L)
    have hen := dislocationEnergy_remark3_le hτ hlam heps hsinθ_pos hle (le_of_lt hrL)
    have hlog_bound := neg_logb_two_sin_le hθ0 hθpi
    have hA_bound : A₀ ≤ |A₀| * (|Real.log θ| + 1) := by
      have h1 : A₀ ≤ |A₀| := le_abs_self _
      have h2 : 0 ≤ |A₀| * |Real.log θ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    have hbracket :
        A₀ - Real.logb 2 (Real.sin θ) ≤
          (|A₀| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1) := by
      linarith
    have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le (le_of_lt hθ0)
    have hfac1 : 0 ≤ 288 * eps * L * τ := by positivity
    have hfac2 :
        0 ≤ (|A₀| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    refine ⟨dislocationStrainGen L τ lam eps θ r r e₁ e₁, singularSetGen L lam eps r r,
      hadm, hpc, ?_⟩
    calc
      dislocationEnergy L τ lam eps
          (dislocationStrainGen L τ lam eps θ r r e₁ e₁) (singularSetGen L lam eps r r)
          ≤ 288 * eps * L * τ * Real.sin θ * (A₀ - Real.logb 2 (Real.sin θ)) := hen
      _ ≤ 288 * eps * L * τ * Real.sin θ *
            ((|A₀| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1)) := by
            gcongr
      _ ≤ 288 * eps * L * τ * θ *
            ((|A₀| + (|Real.log (2 / Real.pi)| + 1) / Real.log 2) * (|Real.log θ| + 1)) := by
            gcongr
      _ = C * eps * θ * (|Real.log θ| + 1) := by
            dsimp [C]; ring
  · push Not at hor
    obtain ⟨b₁, b₂, φ, η, C, hlat, _, hb₁, hb₂, hsd, hsφ, hsη, hC_pos, hbound⟩ :=
      exists_admissible_bravais_lauteri_luckhaus_bound hL hl hτ hlam hu hor.1 hor.2
    refine ⟨C, hC_pos, fun {eps θ} heps hθ0 hθpi hgen _ ↦ ?_⟩
    obtain ⟨hle₁, hle₂, hl₁, hl₂⟩ := hgen b₁ b₂ φ η hlat hb₁ hb₂ hsd hsφ hsη
    exact hbound heps hθ0 hθpi hle₁ hle₂ hl₁ hl₂

/-! ### Joint Non-Vacuity Witness on the Hexagonal Lattice (Figure 3) -/

/-- Concrete joint non-vacuity witness on the hexagonal Bravais lattice from Figure 3
(`b_1 = (\cos(\pi/6), \sin(\pi/6))`, `b_2 = (\cos(-\pi/3), \sin(-\pi/3))`) with
`L = 10`, `l = 1`, `\tau = 1`, `\lambda = 1/16`, `\varepsilon = 1/4`, and `\theta = \pi/6`:
all hypotheses of the main theorems hold simultaneously, `(\beta, S)` is admissible and piecewise
constant, satisfies Eq. (23), and requires a genuinely nonempty singular set `S`. -/
theorem intended_domain_joint_witness :
    let φ : ℝ := Real.pi / 6
    let η : ℝ := -Real.pi / 3
    let b₁ : EuclideanSpace ℝ (Fin 2) := unitDir φ
    let b₂ : EuclideanSpace ℝ (Fin 2) := unitDir η
    let L : ℝ := 10
    let l : ℝ := 1
    let τ : ℝ := 1
    let lam : ℝ := 1 / 16
    let eps : ℝ := 1 / 4
    let θ : ℝ := Real.pi / 6
    let β := dislocationStrain L τ lam eps θ φ η b₁ b₂
    let S := singularSet L τ lam eps θ φ η
    IsBravaisGenerators b₁ b₂ ∧
    IsAdmissible L l τ lam eps θ b₁ b₂ β S ∧
    IsPiecewiseConstantOn (crystalDomain L) β ∧
    dislocationEnergy L τ lam eps β S ≤
      288 * eps * L * readShockleyE0 τ φ η * Real.sin θ *
        (readShockleyA τ lam φ η - Real.logb 2 (Real.sin θ)) ∧
    ¬ IsCurlFreeOff L lam eps β ∅ := by
  intro φ η b₁ b₂ L l τ lam eps θ β S
  have hpi3 : Real.pi / 3 = Real.pi / 2 - Real.pi / 6 := by ring
  have hsin_pi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [hpi3, Real.sin_pi_div_two_sub, Real.cos_pi_div_six]
  have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := by
    rw [hpi3, Real.cos_pi_div_two_sub, Real.sin_pi_div_six]
  have hsinφ : Real.sin φ = 1 / 2 := by dsimp [φ]; exact Real.sin_pi_div_six
  have hcosφ : Real.cos φ = Real.sqrt 3 / 2 := by dsimp [φ]; exact Real.cos_pi_div_six
  have hsinη : Real.sin η = -(Real.sqrt 3 / 2) := by
    dsimp [η]; rw [neg_div, Real.sin_neg, hsin_pi3]
  have hcosη : Real.cos η = 1 / 2 := by
    dsimp [η]; rw [neg_div, Real.cos_neg, hcos_pi3]
  have hdiff : φ - η = Real.pi / 2 := by dsimp [φ, η]; ring
  have hsin_diff : Real.sin (φ - η) = 1 := by rw [hdiff, Real.sin_pi_div_two]
  have hsinθ : Real.sin θ = 1 / 2 := by dsimp [θ]; exact Real.sin_pi_div_six
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hb₁_norm : ‖b₁‖ = 1 := norm_unitDir φ
  have hb₂_norm : ‖b₂‖ = 1 := norm_unitDir η
  have hb_li : LinearIndependent ℝ ![b₁, b₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      b₁, b₂, unitDir_apply_zero, unitDir_apply_one, hcosφ, hsinφ, hcosη, hsinη] at h0 h1
    have hg0 : g 0 = 0 := by nlinarith [h0, h1, hsqrt3_sq]
    have hg1 : g 1 = 0 := by nlinarith [h0, h1, hsqrt3_sq]
    intro i
    fin_cases i <;> assumption
  have hr₀ : rTarget τ eps θ φ η 0 = 1 / (4 * Real.sqrt 3) := by
    rw [rTarget_zero]
    dsimp [τ, eps]
    rw [hsin_diff, hsinθ, hsinη]
    field_simp [ne_of_gt hsqrt3_pos]
    ring
  have hr₁ : rTarget τ eps θ φ η 1 = 1 / 4 := by
    rw [rTarget_one]
    dsimp [τ, eps]
    rw [hsin_diff, hsinθ]
    norm_num
  have hle₁ : 2 * lam * eps ≤ rTarget τ eps θ φ η 0 := by
    rw [hr₀]; dsimp [lam, eps]
    have hnum : (2 : ℝ) * (1 / 16) * (1 / 4) = 1 / 32 := by norm_num
    rw [hnum, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hle₂ : 2 * lam * eps ≤ rTarget τ eps θ φ η 1 := by
    rw [hr₁]; dsimp [lam, eps]; norm_num
  have hr₁L : rTarget τ eps θ φ η 0 < L := by
    rw [hr₀]; dsimp [L]
    have hlt_one : 1 / (4 * Real.sqrt 3) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hr₂L : rTarget τ eps θ φ η 1 < L := by
    rw [hr₁]; dsimp [L]; norm_num
  have hl₁ : l < L - 2 * rTarget τ eps θ φ η 0 := by
    rw [hr₀]; dsimp [L, l]
    have hlt_one : 2 * (1 / (4 * Real.sqrt 3)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hl₂ : l < L - 2 * rTarget τ eps θ φ η 1 := by
    rw [hr₁]; dsimp [L, l]; norm_num
  have hβ_eq : β =
      dislocationStrainGen L τ lam eps θ
        (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) b₁ b₂ :=
    funext fun x ↦ dislocationStrain_def _ _ _ _ _ _ _ _ _ x
  refine ⟨⟨hb₁_norm, hb₂_norm, hb_li⟩,
    isAdmissible_dislocationStrain (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      hle₁ hle₂ hr₁L hr₂L hl₁ hl₂,
    ?_,
    dislocationEnergy_le (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)
      hle₁ hle₂ (le_of_lt hr₁L) (le_of_lt hr₂L),
    ?_⟩
  · rw [hβ_eq]
    exact isPiecewiseConstantOn_dislocationStrainGen L τ lam eps θ
      (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) b₁ b₂ (crystalDomain L)
  · rw [hβ_eq]
    exact exists_not_isCurlFreeOff (by norm_num) (by positivity)
      hle₁ hle₂ (by linarith) (by linarith) (by linarith) b₁ b₂

end Papers.arxiv_2604_20287
