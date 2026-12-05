module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18356.InteractionDefectAndConjecture
public import Papers.arxiv_2609_18356.SquareLatticeTower

/-!
# Nearest-Neighbor 2D Ising Model in the Inverse-Limit Physical Subspace

This module constructs the nearest-neighbor two-dimensional Ising interaction `Φ_J` on the
infinite square lattice `Λ_∞ = ℤ × ℤ` (`squareLatticeInfiniteTower`), proves that it satisfies
`IsAbsSummable`, `IsSymmetricInteraction`, and `HasLinearDiamDecay` (`Eq1`), embeds it into
`squareLatticeCoveringTower.PhysicalSubspace` via `proposition_2_8`, identifies its finite-volume
components `H^{Φ_J}_n` with the periodic-torus 2D Ising Hamiltonians, and computes its exact
energy-density norm `‖H^{Φ_J}‖ = 2 |J|` and quotient norm `‖[H^{Φ_J}]‖_{𝒱̂} = 2 |J|` (`> 0` for
`J ≠ 0`).

Together with `SquareLatticeTower`, this provides a concrete, non-degenerate intended-domain model
jointly inhabiting `CoveringRGTTower`, `InfiniteLatticeTower`, `PhysicalSubspace`, `QuotientVPhys`,
and the hypotheses of `Theorem 2.5`, `Theorem 2.6`, `Theorem 2.7`, `Proposition 2.8`,
`Theorem 2.11`, `Lemma 3.1`, `Corollary 3.2`, and `Lemma 3.3` in `arXiv:2609.18356v1`.

## Main declarations

* `Papers.arxiv_2609_18356.sqBondFinset`, `IsSqNNBond`, `ising2DInteraction`: nearest-neighbor
  bond subsets `{p, p + e_d} ⊂ ℤ × ℤ` and the 2D Ising interaction `Φ_J` with coupling `J : ℝ`.
* `Papers.arxiv_2609_18356.isAbsSummable_ising2DInteraction`,
  `isSymmetricInteraction_ising2DInteraction`, `hasLinearDiamDecay_ising2DInteraction`:
  verification of `Φ_J ∈ ℬ¹`, `(ℤ² × ℤ₂)`-invariance, and linear diameter decay (`Eq1`).
* `Papers.arxiv_2609_18356.ising2DPhysical`, `ising2DPhysical_level_eq`: the physical
  inverse-limit 2D Ising Hamiltonian `H^{Φ_J} ∈ 𝒱_phys` and its exact periodic-torus spin-pair
  formula on `Λ_n = (ZMod (2^(n+1)))²`.
* `Papers.arxiv_2609_18356.norm_ising2DPhysical`, `norm_quotient_ising2DPhysical`,
  `quotient_ising2DPhysical_ne_zero`: exact norms `‖H^{Φ_J}‖ = 2 |J|` and
  `‖[H^{Φ_J}]‖_{𝒱̂} = 2 |J|`, establishing non-degeneracy `[H^{Φ_J}] ≠ 0` whenever `J ≠ 0`.

## Source correspondence

* Section 2 (`Example 2.1`, lines 502–538), Section 2.1 (`Proposition 2.8` / `Eq1`, lines 755–832),
  and Section 3 (`Lemma 3.1`, lines 946–988) in `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18356

open Filter Topology Finset BigOperators Function ProbabilityTheory
open scoped Graph

attribute [local instance] Finset.fintypeCoeSort
attribute [local instance] CoveringRGTTower.fintypeVertex
attribute [local instance] CoveringRGTTower.decEqVertex
attribute [local instance] InfiniteLatticeTower.decEqInfVertex
attribute [local instance] InfiniteLatticeTower.infSymGroup
attribute [local instance] InfiniteLatticeTower.infSymAction

/-- Nearest-neighbor bond `{p, sqInfStep p d}` in `squareLatticeInfiniteTower.VInf`. -/
noncomputable def sqBondFinset (p : ℤ × ℤ) (d : Dir2D) :
    Finset squareLatticeInfiniteTower.VInf :=
  {⟨p, trivial⟩, ⟨sqInfStep p d, trivial⟩}

theorem sqBondFinset_def (p : ℤ × ℤ) (d : Dir2D) :
    sqBondFinset p d = {⟨p, trivial⟩, ⟨sqInfStep p d, trivial⟩} := by rfl

private def vtxCoord (u : squareLatticeInfiniteTower.VInf) : ℤ × ℤ := u.1

@[simp]
private lemma vtxCoord_mk (p : ℤ × ℤ) :
    vtxCoord (⟨p, trivial⟩ : squareLatticeInfiniteTower.VInf) = p := rfl

private lemma vtxCoord_injective : Injective vtxCoord :=
  fun _ _ h ↦ Subtype.ext h

@[simp]
private lemma mem_sqBondFinset_iff (u : squareLatticeInfiniteTower.VInf) (p : ℤ × ℤ) (d : Dir2D) :
    u ∈ sqBondFinset p d ↔ vtxCoord u = p ∨ vtxCoord u = sqInfStep p d := by
  simp only [sqBondFinset, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.imp (congrArg vtxCoord) (congrArg vtxCoord),
    fun h ↦ h.imp (fun h1 ↦ vtxCoord_injective h1) (fun h2 ↦ vtxCoord_injective h2)⟩

private lemma sqInfStep_ne_self (p : ℤ × ℤ) (d : Dir2D) :
    (⟨p, trivial⟩ : squareLatticeInfiniteTower.VInf) ≠ ⟨sqInfStep p d, trivial⟩ := by
  intro h
  have hp : p = sqInfStep p d := congrArg vtxCoord h
  cases d
  · have h1 := congrArg Prod.fst hp; simp at h1
  · have h2 := congrArg Prod.snd hp; simp at h2

@[simp]
theorem card_sqBondFinset (p : ℤ × ℤ) (d : Dir2D) : (sqBondFinset p d).card = 2 :=
  Finset.card_pair (sqInfStep_ne_self p d)

theorem sqBondFinset_nonempty (p : ℤ × ℤ) (d : Dir2D) : (sqBondFinset p d).Nonempty :=
  ⟨⟨p, trivial⟩, by simp⟩

/-- Two nearest-neighbor bond Finsets `{p₁, p₁ + e_{d₁}}` and `{p₂, p₂ + e_{d₂}}` are equal iff
their base points and directions coincide. -/
theorem sqBondFinset_inj {p₁ p₂ : ℤ × ℤ} {d₁ d₂ : Dir2D} :
    sqBondFinset p₁ d₁ = sqBondFinset p₂ d₂ ↔ p₁ = p₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hd⟩ ↦ by rw [hp, hd]⟩
  have hm₁ : (⟨p₁, trivial⟩ : squareLatticeInfiniteTower.VInf) ∈ sqBondFinset p₂ d₂ :=
    h ▸ Finset.mem_insert_self _ _
  have hm₂ : (⟨sqInfStep p₁ d₁, trivial⟩ : squareLatticeInfiniteTower.VInf) ∈ sqBondFinset p₂ d₂ :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [mem_sqBondFinset_iff, vtxCoord_mk] at hm₁ hm₂
  rcases p₁ with ⟨x₁, y₁⟩
  rcases p₂ with ⟨x₂, y₂⟩
  cases d₁ <;> cases d₂ <;>
    simp only [sqInfStep_horiz, sqInfStep_vert, Prod.mk.injEq] at hm₁ hm₂
  · refine ⟨Prod.ext (by omega) (by omega), rfl⟩
  · exfalso; omega
  · exfalso; omega
  · refine ⟨Prod.ext (by omega) (by omega), rfl⟩

/-- Predicate that a finite vertex subset `Γ ⊂ V(sqInfGraph)` is a nearest-neighbor bond of `ℤ²`. -/
def IsSqNNBond (Γ : Finset squareLatticeInfiniteTower.VInf) : Prop :=
  ∃ (p : ℤ × ℤ) (d : Dir2D), Γ = sqBondFinset p d

theorem isSqNNBond_iff (Γ : Finset squareLatticeInfiniteTower.VInf) :
    IsSqNNBond Γ ↔ ∃ (p : ℤ × ℤ) (d : Dir2D), Γ = sqBondFinset p d := by rfl

theorem card_eq_two_of_isSqNNBond {Γ : Finset squareLatticeInfiniteTower.VInf}
    (h : IsSqNNBond Γ) : Γ.card = 2 := by
  rcases h with ⟨p, d, rfl⟩
  exact card_sqBondFinset p d

/-- Nearest-neighbor 2D Ising interaction `Φ_J` on `ℤ × ℤ` with coupling `J ∈ ℝ`
(`Φ_Γ(σ) = -J ∏_{x ∈ Γ} σ_x` when `Γ` is a nearest-neighbor bond, and `0` otherwise). -/
noncomputable def ising2DInteraction (J : ℝ) : Interaction squareLatticeInfiniteTower.VInf where
  potential Γ σ := by
    classical
    exact if IsSqNNBond Γ then -J * ∏ x : Γ, isingSpin (σ x) else 0
  potential_empty σ := by
    classical
    have hnot : ¬ IsSqNNBond ∅ := fun h ↦ by
      have hc := card_eq_two_of_isSqNNBond h
      simp at hc
    simp [hnot]

theorem ising2DInteraction_potential_of_bond (J : ℝ)
    {Γ : Finset squareLatticeInfiniteTower.VInf} (h : IsSqNNBond Γ) (σ : Γ → Bool) :
    (ising2DInteraction J).potential Γ σ = -J * ∏ x : Γ, isingSpin (σ x) := by
  classical
  change (if IsSqNNBond Γ then -J * ∏ x : Γ, isingSpin (σ x) else 0) = _
  simp [h]

theorem ising2DInteraction_potential_of_not_bond (J : ℝ)
    {Γ : Finset squareLatticeInfiniteTower.VInf} (h : ¬ IsSqNNBond Γ) (σ : Γ → Bool) :
    (ising2DInteraction J).potential Γ σ = 0 := by
  classical
  change (if IsSqNNBond Γ then -J * ∏ x : Γ, isingSpin (σ x) else 0) = 0
  simp [h]

theorem supNorm_ising2DInteraction_of_bond (J : ℝ)
    {Γ : Finset squareLatticeInfiniteTower.VInf} (h : IsSqNNBond Γ) :
    (ising2DInteraction J).supNorm Γ = |J| := by
  have habs : ∀ σ : Γ → Bool, |(ising2DInteraction J).potential Γ σ| = |J| := fun σ ↦ by
    rw [ising2DInteraction_potential_of_bond J h σ, abs_mul, abs_neg, Finset.abs_prod]
    have h1 : (∏ x : Γ, |isingSpin (σ x)|) = 1 :=
      Finset.prod_eq_one fun x _ ↦ abs_isingSpin (σ x)
    rw [h1, mul_one]
  apply le_antisymm
  · rw [(ising2DInteraction J).supNorm_le_iff (abs_nonneg J)]
    intro σ; rw [habs σ]
  · rw [← habs (fun _ ↦ true)]
    exact (ising2DInteraction J).abs_potential_le_supNorm Γ _

theorem supNorm_ising2DInteraction_of_not_bond (J : ℝ)
    {Γ : Finset squareLatticeInfiniteTower.VInf} (h : ¬ IsSqNNBond Γ) :
    (ising2DInteraction J).supNorm Γ = 0 := by
  apply le_antisymm _ ((ising2DInteraction J).supNorm_nonneg Γ)
  rw [(ising2DInteraction J).supNorm_le_iff le_rfl]
  intro σ
  rw [ising2DInteraction_potential_of_not_bond J h σ, abs_zero]

/-- `ℤ₂` spin-flip invariance of `ising2DInteraction J`. -/
theorem isZ2Invariant_ising2DInteraction (J : ℝ) : (ising2DInteraction J).IsZ2Invariant := by
  rw [Interaction.isZ2Invariant_def]
  intro Γ σ
  by_cases h : IsSqNNBond Γ
  · rw [ising2DInteraction_potential_of_bond J h, ising2DInteraction_potential_of_bond J h]
    congr 1
    have hneg : (∏ x : Γ, isingSpin (!σ x)) = ∏ x : Γ, ((-1 : ℝ) * isingSpin (σ x)) :=
      Finset.prod_congr rfl fun x _ ↦ by rw [isingSpin_not]; ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      card_eq_two_of_isSqNNBond h]
    ring
  · rw [ising2DInteraction_potential_of_not_bond J h,
      ising2DInteraction_potential_of_not_bond J h]

private def symShift (g : squareLatticeInfiniteTower.InfSym) : ℤ × ℤ :=
  (Multiplicative.toAdd (g : sqInfSym) : ℤ × ℤ)

private lemma symShift_smul_val (g : squareLatticeInfiniteTower.InfSym)
    (x : squareLatticeInfiniteTower.VInf) :
    vtxCoord (g • x) = vtxCoord x - symShift g :=
  rfl

private lemma translateFinset_sqBondFinset (g : squareLatticeInfiniteTower.InfSym)
    (p : ℤ × ℤ) (d : Dir2D) :
    squareLatticeInfiniteTower.translateFinset g (sqBondFinset p d) =
      sqBondFinset (p - symShift g) d := by
  refine Finset.ext fun u ↦ ?_
  rw [squareLatticeInfiniteTower.mem_translateFinset_iff, mem_sqBondFinset_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sqBondFinset_iff] at hx
    rcases hx with hx | hx
    · refine Or.inl ?_
      rw [symShift_smul_val, hx]
    · refine Or.inr ?_
      rw [symShift_smul_val, hx]
      cases d <;> ext <;> simp <;> omega
  · rintro (hu | hu)
    · refine ⟨⟨p, trivial⟩, by simp, vtxCoord_injective ?_⟩
      rw [symShift_smul_val, vtxCoord_mk, hu]
    · refine ⟨⟨sqInfStep p d, trivial⟩, by simp, vtxCoord_injective ?_⟩
      rw [symShift_smul_val, vtxCoord_mk, hu]
      cases d <;> ext <;> simp <;> omega

private lemma isSqNNBond_translateFinset_iff (g : squareLatticeInfiniteTower.InfSym)
    (Γ : Finset squareLatticeInfiniteTower.VInf) :
    IsSqNNBond (squareLatticeInfiniteTower.translateFinset g Γ) ↔ IsSqNNBond Γ := by
  refine ⟨fun ⟨q, d, hq⟩ ↦ ?_, fun ⟨p, d, hp⟩ ↦ ⟨p - symShift g, d, hp ▸
    translateFinset_sqBondFinset g p d⟩⟩
  refine ⟨q - symShift g⁻¹, d, ?_⟩
  rw [← translateFinset_sqBondFinset g⁻¹ q d, ← hq]
  refine Finset.ext fun y ↦ ?_
  rw [squareLatticeInfiniteTower.mem_translateFinset_iff]
  refine ⟨fun hy ↦ ⟨g • y, (squareLatticeInfiniteTower.mem_translateFinset_iff g Γ _).mpr
      ⟨y, hy, rfl⟩, inv_smul_smul g y⟩, ?_⟩
  rintro ⟨w, hw, hwy⟩
  rcases (squareLatticeInfiniteTower.mem_translateFinset_iff g Γ w).mp hw with ⟨z, hz, hzw⟩
  rw [← hwy, ← hzw, inv_smul_smul]
  exact hz

/-- Full `(ℤ² × ℤ₂)` symmetry invariance of `ising2DInteraction J`. -/
theorem isSymmetricInteraction_ising2DInteraction (J : ℝ) :
    squareLatticeInfiniteTower.IsSymmetricInteraction (ising2DInteraction J) := by
  rw [squareLatticeInfiniteTower.isSymmetricInteraction_iff]
  refine ⟨isZ2Invariant_ising2DInteraction J, fun g Γ σ ↦ ?_⟩
  by_cases h : IsSqNNBond Γ
  · have hg : IsSqNNBond (squareLatticeInfiniteTower.translateFinset g Γ) :=
      (isSqNNBond_translateFinset_iff g Γ).mpr h
    rw [ising2DInteraction_potential_of_bond J hg, ising2DInteraction_potential_of_bond J h]
    congr 1
    let e : Γ ≃ squareLatticeInfiniteTower.translateFinset g Γ :=
      { toFun := fun x ↦ ⟨g • x.1,
          (squareLatticeInfiniteTower.mem_translateFinset_iff g Γ _).mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨g⁻¹ • y.1, by
          rcases (squareLatticeInfiniteTower.mem_translateFinset_iff g Γ y.1).mp y.2 with
            ⟨x, hx, hxy⟩
          rw [← hxy, inv_smul_smul]; exact hx⟩
        left_inv := fun x ↦ Subtype.ext (inv_smul_smul g x.1)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul g y.1) }
    exact (Equiv.prod_comp e (fun y ↦ isingSpin (σ y))).symm
  · have hg : ¬ IsSqNNBond (squareLatticeInfiniteTower.translateFinset g Γ) :=
      mt (isSqNNBond_translateFinset_iff g Γ).mp h
    rw [ising2DInteraction_potential_of_not_bond J hg,
      ising2DInteraction_potential_of_not_bond J h]

private lemma sqOrigin_eq :
    squareLatticeInfiniteTower.origin = (⟨(0, 0), trivial⟩ : squareLatticeInfiniteTower.VInf) :=
  rfl

private noncomputable def originNNBonds :
    Finset {Γ : Finset squareLatticeInfiniteTower.VInf //
      squareLatticeInfiniteTower.origin ∈ Γ} :=
  { ⟨sqBondFinset (0, 0) .horiz, by rw [sqOrigin_eq, mem_sqBondFinset_iff]; simp⟩,
    ⟨sqBondFinset (-1, 0) .horiz, by rw [sqOrigin_eq, mem_sqBondFinset_iff]; simp⟩,
    ⟨sqBondFinset (0, 0) .vert, by rw [sqOrigin_eq, mem_sqBondFinset_iff]; simp⟩,
    ⟨sqBondFinset (0, -1) .vert, by rw [sqOrigin_eq, mem_sqBondFinset_iff]; simp⟩ }

private lemma not_isSqNNBond_of_notMem_originNNBonds
    {Γ : {Γ : Finset squareLatticeInfiniteTower.VInf // squareLatticeInfiniteTower.origin ∈ Γ}}
    (hΓ : Γ ∉ originNNBonds) : ¬ IsSqNNBond Γ.1 := by
  rintro ⟨⟨px, py⟩, d, hp⟩
  apply hΓ
  have h0 : squareLatticeInfiniteTower.origin ∈ sqBondFinset (px, py) d := hp ▸ Γ.2
  rw [sqOrigin_eq, mem_sqBondFinset_iff, vtxCoord_mk] at h0
  simp only [originNNBonds, Finset.mem_insert, Finset.mem_singleton]
  cases d
  · simp only [sqInfStep_horiz, Prod.mk.injEq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Subtype.ext (hp.trans (by congr 1; exact Prod.ext h1.symm h2.symm)))
    · exact Or.inr (Or.inl (Subtype.ext (hp.trans
        (by congr 1; exact Prod.ext (by omega) h2.symm))))
  · simp only [sqInfStep_vert, Prod.mk.injEq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (hp.trans
        (by congr 1; exact Prod.ext h1.symm h2.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext (hp.trans
        (by congr 1; exact Prod.ext h1.symm (by omega))))))

/-- Absolute summability `Φ_J ∈ ℬ¹` of the 2D nearest-neighbor Ising interaction. -/
theorem isAbsSummable_ising2DInteraction (J : ℝ) :
    (ising2DInteraction J).IsAbsSummable squareLatticeInfiniteTower.origin := by
  rw [Interaction.isAbsSummable_def]
  refine summable_of_ne_finset_zero (s := originNNBonds) fun Γ hΓ ↦ ?_
  exact supNorm_ising2DInteraction_of_not_bond J (not_isSqNNBond_of_notMem_originNNBonds hΓ)

/-- Linear diameter-decay `∑_{Γ ∋ 0} diam(Γ) ‖(Φ_J)_Γ‖_∞ < ∞` (`Eq1`) for the 2D Ising model. -/
theorem hasLinearDiamDecay_ising2DInteraction (J : ℝ) :
    (ising2DInteraction J).HasLinearDiamDecay squareLatticeInfiniteTower.subsetDiam
      squareLatticeInfiniteTower.origin := by
  rw [Interaction.hasLinearDiamDecay_def]
  refine summable_of_ne_finset_zero (s := originNNBonds) fun Γ hΓ ↦ ?_
  rw [supNorm_ising2DInteraction_of_not_bond J (not_isSqNNBond_of_notMem_originNNBonds hΓ),
    mul_zero]

/-- By `Proposition 2.8`, the 2D nearest-neighbor Ising Hamiltonian `H^{Φ_J}` belongs to
`squareLatticeCoveringTower.PhysicalSubspace` (`𝒱_phys`). -/
theorem ising2D_mem_physicalSubspace (J : ℝ) :
    squareLatticeInfiniteTower.interactionHamiltonian
      (isAbsSummable_ising2DInteraction J) (isSymmetricInteraction_ising2DInteraction J) ∈
      squareLatticeCoveringTower.PhysicalSubspace :=
  squareLatticeInfiniteTower.proposition_2_8 (isAbsSummable_ising2DInteraction J)
    (isSymmetricInteraction_ising2DInteraction J) (hasLinearDiamDecay_ising2DInteraction J)

/-- The 2D nearest-neighbor Ising Hamiltonian `H^{Φ_J}` as an element of `𝒱_phys`. -/
noncomputable def ising2DPhysical (J : ℝ) : squareLatticeCoveringTower.PhysicalSubspace :=
  ⟨squareLatticeInfiniteTower.interactionHamiltonian
      (isAbsSummable_ising2DInteraction J) (isSymmetricInteraction_ising2DInteraction J),
    ising2D_mem_physicalSubspace J⟩

/-! ### Explicit Periodic-Torus Formula and Non-Degenerate Norm `‖[H^{Φ_J}]‖_{𝒱̂} = 2 |J|` -/

private def levelCoord (n : ℕ) (v : squareLatticeInfiniteTower.VAt n) :
    ZMod (sqSide n) × ZMod (sqSide n) := v.1

private lemma levelCoord_injective (n : ℕ) : Injective (levelCoord n) :=
  fun _ _ h ↦ Subtype.ext h

private lemma sqTower_infProj_coe (n : ℕ) (p : ℤ × ℤ) :
    levelCoord n ((squareLatticeInfiniteTower.infProj n).toVertex
      (⟨p, trivial⟩ : squareLatticeInfiniteTower.VInf)) =
      ((p.1 : ZMod (sqSide n)), (p.2 : ZMod (sqSide n))) :=
  sqInfProj_toVertex_coe n ⟨p, trivial⟩

private noncomputable def torusEdgeOrbit (n : ℕ)
    (e : (ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D) :
    squareLatticeInfiniteTower.OrbitSet n :=
  Quotient.mk _ ⟨sqBondFinset ((e.1.1.val : ℤ), (e.1.2.val : ℤ)) e.2,
    sqBondFinset_nonempty _ _⟩

private lemma torusEdgeOrbit_injective (n : ℕ) : Injective (torusEdgeOrbit n) := by
  rintro ⟨q₁, d₁⟩ ⟨q₂, d₂⟩ h
  obtain ⟨dn, hmap⟩ :=
    (quotient_deckSetoidFor_eq_iff (squareLatticeInfiniteTower.infProj n) _ _).mp h
  obtain ⟨g, hg⟩ := squareLatticeInfiniteTower.deck_in_infSym_smul n dn
  have htr : (sqBondFinset ((q₁.1.val : ℤ), (q₁.2.val : ℤ)) d₁).map
      dn.1.toIso.vertexEquiv.toEmbedding =
      squareLatticeInfiniteTower.translateFinset g
        (sqBondFinset ((q₁.1.val : ℤ), (q₁.2.val : ℤ)) d₁) := by
    refine Finset.ext fun x ↦ ?_
    rw [Finset.mem_map, squareLatticeInfiniteTower.mem_translateFinset_iff]
    simp only [Equiv.toEmbedding_apply, hg]
  change sqBondFinset ((q₂.1.val : ℤ), (q₂.2.val : ℤ)) d₂ =
    (sqBondFinset ((q₁.1.val : ℤ), (q₁.2.val : ℤ)) d₁).map
      dn.1.toIso.vertexEquiv.toEmbedding at hmap
  rw [htr, translateFinset_sqBondFinset] at hmap
  obtain ⟨hp, hd⟩ := sqBondFinset_inj.mp hmap.symm
  subst hd
  let u₁ : squareLatticeInfiniteTower.VInf := ⟨((q₁.1.val : ℤ), (q₁.2.val : ℤ)), trivial⟩
  let u₂ : squareLatticeInfiniteTower.VInf := ⟨((q₂.1.val : ℤ), (q₂.2.val : ℤ)), trivial⟩
  have hvtx : dn.1.toIso.vertexEquiv u₁ = u₂ := by
    rw [hg u₁]
    apply vtxCoord_injective
    rw [symShift_smul_val, vtxCoord_mk, vtxCoord_mk]
    exact hp
  have hproj := congrArg (fun φ ↦ φ.toVertex u₁) dn.2
  change (squareLatticeInfiniteTower.infProj n).toVertex (dn.1.toIso.vertexEquiv u₁) =
    (squareLatticeInfiniteTower.infProj n).toVertex u₁ at hproj
  rw [hvtx] at hproj
  have hval := congrArg (levelCoord n) hproj
  rw [sqTower_infProj_coe, sqTower_infProj_coe] at hval
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hval
  exact Prod.ext hval.symm rfl

/-- Exact finite-torus Ising Hamiltonian formula at level `n`:
`H^{Φ_J}_n(σ) = ∑_{(q, d)} (-J) s_q s_{q + e_d}` on `Λ_n = (ZMod (2^(n+1)))²`. -/
theorem ising2DPhysical_level_eq (J : ℝ) (n : ℕ)
    (σ : SpinConfig (squareLatticeCoveringTower.VAt n)) :
    (ising2DPhysical J).1.level n σ =
      ∑ e : (ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D,
        (-J) * isingSpin (σ ⟨e.1, trivial⟩) *
          isingSpin (σ ⟨sqLevelStep n e.1 e.2, trivial⟩) := by
  classical
  let σ' : SpinConfig (squareLatticeInfiniteTower.VAt n) := σ
  have hlev : (ising2DPhysical J).1.level n σ =
      ∑' O : squareLatticeInfiniteTower.OrbitSet n,
        squareLatticeInfiniteTower.orbitEnergy
          (isSymmetricInteraction_ising2DInteraction J) n σ' O :=
    (congrFun
      (squareLatticeInfiniteTower.interactionHamiltonian_level
        (isAbsSummable_ising2DInteraction J) (isSymmetricInteraction_ising2DInteraction J) n)
      σ').trans
      (squareLatticeInfiniteTower.interactionLevelHamiltonian_def
        (isSymmetricInteraction_ising2DInteraction J) n σ')
  rw [hlev]
  have hsupp : ∀ O : squareLatticeInfiniteTower.OrbitSet n,
      O ∉ Finset.univ.image (torusEdgeOrbit n) →
        squareLatticeInfiniteTower.orbitEnergy
          (isSymmetricInteraction_ising2DInteraction J) n σ' O = 0 := by
    intro O hO
    induction O using Quotient.inductionOn with
    | h A =>
      rw [squareLatticeInfiniteTower.orbitEnergy_mk]
      refine ising2DInteraction_potential_of_not_bond J (fun ⟨u, dir, hu⟩ ↦ hO ?_) _
      let uV : squareLatticeInfiniteTower.VInf := ⟨u, trivial⟩
      let q : ZMod (sqSide n) × ZMod (sqSide n) :=
        levelCoord n ((squareLatticeInfiniteTower.infProj n).toVertex uV)
      refine Finset.mem_image.mpr ⟨(q, dir), Finset.mem_univ _, ?_⟩
      let qV : squareLatticeInfiniteTower.VInf := ⟨((q.1.val : ℤ), (q.2.val : ℤ)), trivial⟩
      have hproj_eq : (squareLatticeInfiniteTower.infProj n).toVertex qV =
          (squareLatticeInfiniteTower.infProj n).toVertex uV := by
        apply levelCoord_injective n
        rw [sqTower_infProj_coe]
        simp [q]
      obtain ⟨dn, hdn⟩ := squareLatticeInfiniteTower.deck_fiber_transitive n qV uV hproj_eq
      obtain ⟨g, hg⟩ := squareLatticeInfiniteTower.deck_in_infSym_smul n dn
      refine (quotient_deckSetoidFor_eq_iff (squareLatticeInfiniteTower.infProj n) _ _).mpr
        ⟨dn, ?_⟩
      have htr : (sqBondFinset ((q.1.val : ℤ), (q.2.val : ℤ)) dir).map
          dn.1.toIso.vertexEquiv.toEmbedding =
          squareLatticeInfiniteTower.translateFinset g
            (sqBondFinset ((q.1.val : ℤ), (q.2.val : ℤ)) dir) := by
        refine Finset.ext fun x ↦ ?_
        rw [Finset.mem_map, squareLatticeInfiniteTower.mem_translateFinset_iff]
        simp only [Equiv.toEmbedding_apply, hg]
      have hsub : ((q.1.val : ℤ), (q.2.val : ℤ)) - symShift g = u :=
        congrArg vtxCoord ((hg qV).symm.trans hdn)
      change A.1 = (sqBondFinset ((q.1.val : ℤ), (q.2.val : ℤ)) dir).map
        dn.1.toIso.vertexEquiv.toEmbedding
      rw [hu, htr, translateFinset_sqBondFinset, hsub]
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun x _ y _ h ↦ torusEdgeOrbit_injective n h)]
  refine Finset.sum_congr rfl fun ⟨q, dir⟩ _ ↦ ?_
  let p : ℤ × ℤ := ((q.1.val : ℤ), (q.2.val : ℤ))
  have hbond : IsSqNNBond (sqBondFinset p dir) := ⟨p, dir, rfl⟩
  dsimp only [torusEdgeOrbit]
  rw [squareLatticeInfiniteTower.orbitEnergy_mk,
    ising2DInteraction_potential_of_bond J hbond]
  have hprod : (∏ x : sqBondFinset p dir,
      isingSpin (squareLatticeInfiniteTower.restrictPullback n σ' (sqBondFinset p dir) x)) =
      isingSpin (σ ⟨q, trivial⟩) * isingSpin (σ ⟨sqLevelStep n q dir, trivial⟩) := by
    have hattach : (Finset.univ : Finset (sqBondFinset p dir)) =
        ({⟨⟨p, trivial⟩, Finset.mem_insert_self _ _⟩,
          ⟨⟨sqInfStep p dir, trivial⟩,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩} :
          Finset (sqBondFinset p dir)) := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [mem_sqBondFinset_iff] at hz
      exact hz.imp (fun h1 ↦ Subtype.ext (vtxCoord_injective h1))
        (fun h2 ↦ Subtype.ext (vtxCoord_injective h2))
    have hne : (⟨⟨p, trivial⟩, Finset.mem_insert_self _ _⟩ : sqBondFinset p dir) ≠
        ⟨⟨sqInfStep p dir, trivial⟩,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
      fun h ↦ sqInfStep_ne_self p dir (congrArg Subtype.val h)
    rw [hattach, Finset.prod_pair hne]
    simp only [squareLatticeInfiniteTower.restrictPullback_apply]
    have hv1 : (squareLatticeInfiniteTower.infProj n).toVertex ⟨p, trivial⟩ =
        (⟨q, trivial⟩ : squareLatticeInfiniteTower.VAt n) := by
      apply levelCoord_injective n
      rw [sqTower_infProj_coe]
      change (((q.1.val : ℤ) : ZMod (sqSide n)), ((q.2.val : ℤ) : ZMod (sqSide n))) = q
      simp
    have hv2 : (squareLatticeInfiniteTower.infProj n).toVertex ⟨sqInfStep p dir, trivial⟩ =
        (⟨sqLevelStep n q dir, trivial⟩ : squareLatticeInfiniteTower.VAt n) := by
      apply levelCoord_injective n
      rw [sqTower_infProj_coe]
      change (((sqInfStep p dir).1 : ZMod (sqSide n)),
        ((sqInfStep p dir).2 : ZMod (sqSide n))) = sqLevelStep n q dir
      cases dir <;> simp [p]
    rw [hv1, hv2]
    rfl
  rw [hprod, mul_assoc]

private lemma card_torusEdges (n : ℕ) :
    Fintype.card ((ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D) =
      2 * squareLatticeCoveringTower.vol n := by
  rw [Fintype.card_prod, CoveringRGTTower.vol_def]
  have hcardV : Fintype.card (squareLatticeCoveringTower.VAt n) =
      Fintype.card (ZMod (sqSide n) × ZMod (sqSide n)) :=
    Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun p ↦ ⟨p, trivial⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
  have hcardD : Fintype.card Dir2D = 2 := by decide
  rw [hcardV, hcardD, mul_comm]

/-- Checkerboard (Néel) spin configuration `(-1)^{x + y}` on `Λ_n = (ZMod (2^(n+1)))²`. -/
def sqNeelConfig (n : ℕ) : SpinConfig (squareLatticeCoveringTower.VAt n) :=
  fun u ↦ (u.1.1.val + u.1.2.val) % 2 == 0

private lemma val_add_one_mod_two (n : ℕ) (x : ZMod (sqSide n)) :
    (x + 1).val % 2 = (x.val + 1) % 2 := by
  have hdvd : 2 ∣ sqSide n := ⟨2 ^ n, by rw [sqSide_def, pow_succ']⟩
  have h1 : (1 : ZMod (sqSide n)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by have := two_le_sqSide n; omega)
  rw [ZMod.val_add, h1, Nat.mod_mod_of_dvd _ hdvd]

private lemma isingSpin_sqNeelConfig_step (n : ℕ)
    (q : ZMod (sqSide n) × ZMod (sqSide n)) (d : Dir2D) :
    isingSpin (sqNeelConfig n ⟨q, trivial⟩) *
      isingSpin (sqNeelConfig n ⟨sqLevelStep n q d, trivial⟩) = -1 := by
  have hpar : ((sqLevelStep n q d).1.val + (sqLevelStep n q d).2.val) % 2 =
      (q.1.val + q.2.val + 1) % 2 := by
    cases d
    · simp only [sqLevelStep_horiz]
      have h := val_add_one_mod_two n q.1
      omega
    · simp only [sqLevelStep_vert]
      have h := val_add_one_mod_two n q.2
      omega
  have hnot : sqNeelConfig n ⟨sqLevelStep n q d, trivial⟩ = !(sqNeelConfig n ⟨q, trivial⟩) := by
    dsimp [sqNeelConfig]
    rw [hpar]
    rcases Nat.mod_two_eq_zero_or_one (q.1.val + q.2.val) with h0 | h1
    · have h0' : (q.1.val + q.2.val + 1) % 2 = 1 := by omega
      simp [h0, h0']
    · have h1' : (q.1.val + q.2.val + 1) % 2 = 0 := by omega
      simp [h1, h1']
  rw [hnot, isingSpin_not, mul_neg, ← sq, isingSpin_sq]

private lemma ising2DPhysical_ferro_eval (J : ℝ) (n : ℕ) :
    (ising2DPhysical J).1.level n (fun _ ↦ true) =
      -(2 * J) * (squareLatticeCoveringTower.vol n : ℝ) := by
  rw [ising2DPhysical_level_eq]
  simp only [isingSpin_true, mul_one, Finset.sum_const, Finset.card_univ, card_torusEdges n,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma ising2DPhysical_neel_eval (J : ℝ) (n : ℕ) :
    (ising2DPhysical J).1.level n (sqNeelConfig n) =
      (2 * J) * (squareLatticeCoveringTower.vol n : ℝ) := by
  rw [ising2DPhysical_level_eq]
  have hterm : ∀ e : (ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D,
      (-J) * isingSpin (sqNeelConfig n ⟨e.1, trivial⟩) *
        isingSpin (sqNeelConfig n ⟨sqLevelStep n e.1 e.2, trivial⟩) = J := fun e ↦ by
    rw [mul_assoc, isingSpin_sqNeelConfig_step n e.1 e.2]
    ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_torusEdges n, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

private lemma abs_ising2DPhysical_level_le (J : ℝ) (n : ℕ)
    (σ : SpinConfig (squareLatticeCoveringTower.VAt n)) :
    |(ising2DPhysical J).1.level n σ| ≤
      2 * |J| * (squareLatticeCoveringTower.vol n : ℝ) := by
  rw [ising2DPhysical_level_eq]
  calc |∑ e : (ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D,
          (-J) * isingSpin (σ ⟨e.1, trivial⟩) *
            isingSpin (σ ⟨sqLevelStep n e.1 e.2, trivial⟩)|
      ≤ ∑ e : (ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D,
          |(-J) * isingSpin (σ ⟨e.1, trivial⟩) *
            isingSpin (σ ⟨sqLevelStep n e.1 e.2, trivial⟩)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _e : (ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D, |J| := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [abs_mul, abs_mul, abs_neg, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
    _ = 2 * |J| * (squareLatticeCoveringTower.vol n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_torusEdges n, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_ofNat]
        ring

theorem topEnergyDensity_ising2DPhysical (J : ℝ) :
    squareLatticeCoveringTower.topEnergyDensity (ising2DPhysical J) = 2 * |J| := by
  have hlev : squareLatticeCoveringTower.levelTopDensity (ising2DPhysical J).1 =
      fun _ ↦ 2 * |J| := by
    ext n
    have hv : 0 < (squareLatticeCoveringTower.vol n : ℝ) :=
      squareLatticeCoveringTower.vol_cast_pos n
    have hsup : Finset.univ.sup' Finset.univ_nonempty ((ising2DPhysical J).1.level n) =
        2 * |J| * (squareLatticeCoveringTower.vol n : ℝ) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
        exact (le_abs_self _).trans (abs_ising2DPhysical_level_le J n σ)
      · rcases le_total 0 J with hJ | hJ
        · rw [abs_of_nonneg hJ, ← ising2DPhysical_neel_eval J n]
          exact Finset.le_sup' ((ising2DPhysical J).1.level n) (Finset.mem_univ _)
        · rw [abs_of_nonpos hJ, show 2 * -J = -(2 * J) by ring, ← ising2DPhysical_ferro_eval J n]
          exact Finset.le_sup' ((ising2DPhysical J).1.level n) (Finset.mem_univ _)
    change Finset.univ.sup' Finset.univ_nonempty ((ising2DPhysical J).1.level n) /
      (squareLatticeCoveringTower.vol n : ℝ) = 2 * |J|
    rw [hsup, mul_div_cancel_right₀ _ hv.ne']
  have ht := squareLatticeCoveringTower.tendsto_levelTopDensity (ising2DPhysical J)
  rw [hlev] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem botEnergyDensity_ising2DPhysical (J : ℝ) :
    squareLatticeCoveringTower.botEnergyDensity (ising2DPhysical J) = -(2 * |J|) := by
  have hlev : squareLatticeCoveringTower.levelBotDensity (ising2DPhysical J).1 =
      fun _ ↦ -(2 * |J|) := by
    ext n
    have hv : 0 < (squareLatticeCoveringTower.vol n : ℝ) :=
      squareLatticeCoveringTower.vol_cast_pos n
    have hinf : Finset.univ.inf' Finset.univ_nonempty ((ising2DPhysical J).1.level n) =
        -(2 * |J|) * (squareLatticeCoveringTower.vol n : ℝ) := by
      apply le_antisymm
      · rcases le_total 0 J with hJ | hJ
        · rw [abs_of_nonneg hJ, ← ising2DPhysical_ferro_eval J n]
          exact Finset.inf'_le ((ising2DPhysical J).1.level n) (Finset.mem_univ _)
        · rw [abs_of_nonpos hJ, show -(2 * -J) = 2 * J by ring, ← ising2DPhysical_neel_eval J n]
          exact Finset.inf'_le ((ising2DPhysical J).1.level n) (Finset.mem_univ _)
      · rw [Finset.le_inf'_iff]
        intro σ _
        have habs := abs_ising2DPhysical_level_le J n σ
        linarith [(abs_le.mp habs).1]
    change Finset.univ.inf' Finset.univ_nonempty ((ising2DPhysical J).1.level n) /
      (squareLatticeCoveringTower.vol n : ℝ) = -(2 * |J|)
    rw [hinf, mul_div_cancel_right₀ _ hv.ne']
  have ht := squareLatticeCoveringTower.tendsto_levelBotDensity (ising2DPhysical J)
  rw [hlev] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Exact energy-density norm `‖H^{Φ_J}‖ = 2 |J|` of the 2D Ising model in `𝒱_phys`. -/
theorem norm_ising2DPhysical (J : ℝ) : ‖ising2DPhysical J‖ = 2 * |J| := by
  rw [squareLatticeCoveringTower.norm_physicalSubspace_eq,
    squareLatticeCoveringTower.energyDensityNorm_eq_max_extremal,
    topEnergyDensity_ising2DPhysical, botEnergyDensity_ising2DPhysical, abs_neg, max_self,
    abs_of_nonneg (by positivity)]

/-- Exact quotient norm `‖[H^{Φ_J}]‖_{𝒱̂} = 2 |J|` of the 2D Ising model in `𝒱̂ = 𝒱_phys / ℝ`. -/
theorem norm_quotient_ising2DPhysical (J : ℝ) :
    ‖(Submodule.Quotient.mk (ising2DPhysical J) :
      squareLatticeCoveringTower.QuotientVPhys)‖ = 2 * |J| := by
  rw [squareLatticeCoveringTower.norm_quotient_mk_eq_half_sub,
    topEnergyDensity_ising2DPhysical, botEnergyDensity_ising2DPhysical]
  ring

/-- Non-degeneracy: for any nonzero coupling `J ≠ 0`, the 2D Ising coset `[H^{Φ_J}] ∈ 𝒱̂` is
strictly non-constant (`[H^{Φ_J}] ≠ 0`, hence `H^{Φ_J} ≠ 0`) and lies in the domain of the
pathology-free renormalization group transformations `R : 𝒱_phys → 𝒱_phys` and `R : 𝒱̂ → 𝒱̂`. -/
theorem quotient_ising2DPhysical_ne_zero {J : ℝ} (hJ : J ≠ 0) :
    (Submodule.Quotient.mk (ising2DPhysical J) :
      squareLatticeCoveringTower.QuotientVPhys) ≠ 0 := by
  intro h0
  have hnorm := norm_quotient_ising2DPhysical J
  rw [h0, norm_zero] at hnorm
  linarith [abs_pos.mpr hJ]

end Papers.arxiv_2609_18356
