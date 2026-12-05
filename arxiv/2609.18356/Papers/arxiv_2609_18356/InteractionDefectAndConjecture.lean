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

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2609_18356.InfiniteLatticeInteractions

/-!
# Physical-Subspace Defect Bound, DLR Renormalization, and Finite-Volume RGT Approximation

This module formalizes the physical-subspace defect bound for infinite-volume interactions with
linear diameter decay, infinite-volume Dobrushin–Lanford–Ruelle (DLR) Gibbs measures and
block-spin renormalization, the finite-volume RGT approximation conjecture, its unconditional
infinite-temperature verification, and its conditional consequence identifying the inverse-limit
RGT with infinite-volume DLR renormalization from Section 1, Section 2, and Section 2.1 of
Fabio Arz, *Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*
(`arXiv:2609.18356v1`).

## Main declarations

* `Papers.arxiv_2609_18356.InfiniteLatticeTower.pieceBoundaryDist`,
  `InfiniteLatticeTower.IsLocalOrbit`, `InfiniteLatticeTower.localOrbitEmbed`,
  `InfiniteLatticeTower.shellTailSum`: boundary shell distances in fundamental domains,
  piece-local deck orbits `S_{n+1}^loc`, their injection into `Fin b × S_n`, and diameter tail sums.
* `Papers.arxiv_2609_18356.InfiniteLatticeTower.proposition_2_8`: every absolutely summable
  `G_∞ × ℤ₂`-invariant interaction `Φ` satisfying `∑_{Γ ∋ 0} diam(Γ) · ‖Φ_Γ‖_∞ < ∞` induces an
  inverse-limit Hamiltonian `H^Φ ∈ 𝒱_phys`.
* `Papers.arxiv_2609_18356.spliceFinsetConfig`,
  `InfiniteLatticeTower.dlrBoundaryHamiltonian`, `InfiniteLatticeTower.dlrSpecPMF`,
  `InfiniteLatticeTower.IsDLRGibbsMeasure`, `InfiniteLatticeTower.IsInfiniteBlockRGTImage`,
  `InfiniteLatticeTower.IsDLRRenormalizedInteraction`: finite-volume configuration splicing,
  conditional Boltzmann specifications, DLR Gibbs measures on `Ω = {-1, 1}^{V(Λ_∞)}`, the
  infinite-volume product block-spin RGT `T`, and DLR renormalized interactions.
* `Papers.arxiv_2609_18356.InfiniteLatticeTower.SatisfiesFiniteVolumeRGTApprox`,
  `InfiniteLatticeTower.satisfiesFiniteVolumeRGTApprox_zero`,
  `InfiniteLatticeTower.ArzConjecture1`: `o(|Λ_n|)` finite-volume RGT approximation of renormalized
  interactions, unconditional verification at infinite temperature `Φ = 0`, and the open
  finite-volume approximation conjecture.
* `Papers.arxiv_2609_18356.InfiniteLatticeTower.corollary_2_10_of_approx`,
  `InfiniteLatticeTower.corollary_2_10`: agreement `R H^Φ = H^{Φ'}` in `𝒱_phys` (including
  automatic membership `H^{Φ'} ∈ 𝒱_phys`) and `R [H^Φ] = [H^{Φ_0}]` in `𝒱̂ = 𝒱_phys / ℝ`.

## Source correspondence

* Section 1 (`lines 100–122`, DLR consistency equations and commutative RG diagram),
  Section 2 (`eqs. 453 & 457`, infinite-volume product block-spin RGT), and
  Section 2.1 (`Proposition 2.8`, `Eq1`, `lines 769–830`; `Conjecture 2.9` / `\label{Conj1}`,
  `lines 836–845`; `Corollary 2.10`, `lines 847–863`) in `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18356

open Filter Topology Finset BigOperators Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Graph

section SplicedConfigurations

/-- Spliced spin configuration on `V` agreeing with `τ : Δ → Bool` on a finite subset `Δ ⊂ V` and
with the boundary configuration `η : SpinConfig V` outside `Δ`, constructed via
`ProbabilityTheory.spliceConfig`. -/
noncomputable def spliceFinsetConfig {V : Type*} (Δ : Finset V) (η : SpinConfig V)
    (τ : Δ → Bool) : SpinConfig V :=
  ProbabilityTheory.spliceConfig Δ
    (fun x ↦ @dite Bool (x ∈ Δ) (Classical.propDecidable (x ∈ Δ)) (fun hx ↦ τ ⟨x, hx⟩)
      (fun _ ↦ false))
    η

theorem spliceFinsetConfig_def {V : Type*} (Δ : Finset V) (η : SpinConfig V) (τ : Δ → Bool) :
    spliceFinsetConfig Δ η τ =
      ProbabilityTheory.spliceConfig Δ
        (fun x ↦ @dite Bool (x ∈ Δ) (Classical.propDecidable (x ∈ Δ)) (fun hx ↦ τ ⟨x, hx⟩)
          (fun _ ↦ false))
        η := by rfl

@[simp]
theorem spliceFinsetConfig_of_mem {V : Type*} {Δ : Finset V} {η : SpinConfig V} {τ : Δ → Bool}
    {x : V} (hx : x ∈ Δ) :
    spliceFinsetConfig Δ η τ x = τ ⟨x, hx⟩ := by
  rw [spliceFinsetConfig_def, ProbabilityTheory.spliceConfig_of_mem hx]
  simp [hx]

@[simp]
theorem spliceFinsetConfig_of_notMem {V : Type*} {Δ : Finset V} {η : SpinConfig V} {τ : Δ → Bool}
    {x : V} (hx : x ∉ Δ) :
    spliceFinsetConfig Δ η τ x = η x := by
  rw [spliceFinsetConfig_def, ProbabilityTheory.spliceConfig_of_notMem hx]

theorem measurable_spliceFinsetConfig {V : Type*} (Δ : Finset V) (τ : Δ → Bool) :
    Measurable fun η : SpinConfig V ↦ spliceFinsetConfig Δ η τ :=
  (ProbabilityTheory.measurable_uncurry_spliceConfig Δ).comp
    (measurable_const.prodMk measurable_id)

end SplicedConfigurations

namespace InfiniteLatticeTower

attribute [local instance] InfiniteLatticeTower.decEqInfVertex
attribute [local instance] InfiniteLatticeTower.countableInfVertex
attribute [local instance] InfiniteLatticeTower.infSymGroup
attribute [local instance] InfiniteLatticeTower.infSymAction
attribute [local instance] CoveringRGTTower.fintypeVertex
attribute [local instance] CoveringRGTTower.decEqVertex
attribute [local instance] CoveringRGTTower.symGroup
attribute [local instance] CoveringRGTTower.symAction
attribute [local instance] Finset.fintypeCoeSort

/-! ### Boundary Shells, Local Orbits, and Physical-Subspace Membership -/

/-- Walk distance `d_{Λ_{n+1}}(ι_i(x), ∂Q_i^{n+1})` in `Λ_{n+1}` from the `i`-th
fundamental-domain lift of `x ∈ V(Λ_n)` to the vertex boundary `∂Q_i^{n+1}`. -/
noncomputable def pieceBoundaryDist (L : InfiniteLatticeTower) (n : ℕ)
    (i : Fin L.toCoveringRGTTower.b) (x : L.toCoveringRGTTower.VAt n) : ℕ :=
  setDist (L.toCoveringRGTTower.graph (n + 1))
    ((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv (i, x)).1
    (vertexBoundary (L.toCoveringRGTTower.fundDom n i)
      (L.toCoveringRGTTower.graph (n + 1)))

theorem pieceBoundaryDist_def (L : InfiniteLatticeTower) (n : ℕ)
    (i : Fin L.toCoveringRGTTower.b) (x : L.toCoveringRGTTower.VAt n) :
    L.pieceBoundaryDist n i x =
      setDist (L.toCoveringRGTTower.graph (n + 1))
        ((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv (i, x)).1
        (vertexBoundary (L.toCoveringRGTTower.fundDom n i)
          (L.toCoveringRGTTower.graph (n + 1))) := by rfl

/-- A `𝒟(π_{∞,n+1})`-orbit `O ∈ S_{n+1}` is piece-local (`O ∈ S_{n+1}^loc`) if its projection to
`Λ_{n+1}` is contained entirely inside a single fundamental domain piece `Q_i^{n+1}`. -/
def IsLocalOrbit (L : InfiniteLatticeTower) (n : ℕ) (O : L.OrbitSet (n + 1)) : Prop :=
  ∃ (i : Fin L.toCoveringRGTTower.b) (A : {S : Finset L.VInf // S.Nonempty}),
    Quotient.mk _ A = O ∧
    ∀ x ∈ A.1, ((L.infProj (n + 1)).toVertex x).1 ∈ V(L.toCoveringRGTTower.fundDom n i)

theorem isLocalOrbit_def (L : InfiniteLatticeTower) (n : ℕ) (O : L.OrbitSet (n + 1)) :
    L.IsLocalOrbit n O =
      ∃ (i : Fin L.toCoveringRGTTower.b) (A : {S : Finset L.VInf // S.Nonempty}),
        Quotient.mk _ A = O ∧
        ∀ x ∈ A.1, ((L.infProj (n + 1)).toVertex x).1 ∈ V(L.toCoveringRGTTower.fundDom n i) := by
  rfl

@[simp]
theorem isLocalOrbit_mk_iff (L : InfiniteLatticeTower) (n : ℕ)
    (A : {S : Finset L.VInf // S.Nonempty}) :
    L.IsLocalOrbit n (Quotient.mk _ A) ↔
      ∃ i : Fin L.toCoveringRGTTower.b,
        ∀ x ∈ A.1, ((L.infProj (n + 1)).toVertex x).1 ∈ V(L.toCoveringRGTTower.fundDom n i) := by
  rw [isLocalOrbit_def]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨i, A, rfl, hi⟩⟩
  rintro ⟨i, B, hBA, hB⟩
  refine ⟨i, fun x hx ↦ ?_⟩
  obtain ⟨d, hd⟩ := (quotient_deckSetoidFor_eq_iff (L.infProj (n + 1)) A B).mp hBA.symm
  have hmem : d.1.toIso.vertexEquiv x ∈ B.1 := by
    rw [hd, Finset.mem_map]
    exact ⟨x, hx, rfl⟩
  have hdeck := congrArg (fun φ ↦ φ.toVertex x) d.2
  change (L.infProj (n + 1)).toVertex (d.1.toIso.vertexEquiv x) =
    (L.infProj (n + 1)).toVertex x at hdeck
  rw [← hdeck]
  exact hB (d.1.toIso.vertexEquiv x) hmem

/-- Canonical embedding of piece-local level-`(n + 1)` orbits `S_{n+1}^loc` into
`Fin b × S_n`, pairing the unique containing piece index `i` with the projected orbit in `S_n`. -/
noncomputable def localOrbitEmbed (L : InfiniteLatticeTower) (n : ℕ)
    (u : {O : L.OrbitSet (n + 1) // L.IsLocalOrbit n O}) :
    Fin L.toCoveringRGTTower.b × L.OrbitSet n :=
  (u.2.choose, L.orbitProj (Nat.le_succ n) u.1)

theorem localOrbitEmbed_snd (L : InfiniteLatticeTower) (n : ℕ)
    (u : {O : L.OrbitSet (n + 1) // L.IsLocalOrbit n O}) :
    (L.localOrbitEmbed n u).2 = L.orbitProj (Nat.le_succ n) u.1 := by rfl

/-- Defining property of `localOrbitEmbed`: `(localOrbitEmbed n u).2 = orbitProj u.1` and `u.1`
has a representative projecting into `Q_{(localOrbitEmbed n u).1}^{n+1}`. -/
theorem localOrbitEmbed_spec (L : InfiniteLatticeTower) (n : ℕ)
    (u : {O : L.OrbitSet (n + 1) // L.IsLocalOrbit n O}) :
    (L.localOrbitEmbed n u).2 = L.orbitProj (Nat.le_succ n) u.1 ∧
    ∃ A : {S : Finset L.VInf // S.Nonempty},
      Quotient.mk _ A = u.1 ∧
      ∀ x ∈ A.1, ((L.infProj (n + 1)).toVertex x).1 ∈
        V(L.toCoveringRGTTower.fundDom n (L.localOrbitEmbed n u).1) :=
  ⟨rfl, u.2.choose_spec⟩

private lemma orbit_mk_eq_of_map_deck (L : InfiniteLatticeTower) (n : ℕ)
    (A B : {S : Finset L.VInf // S.Nonempty}) (d : deckSubgroup (L.infProj n))
    (hd : B.1 = A.1.map d.1.toIso.vertexEquiv.toEmbedding) :
    (Quotient.mk (deckSetoidFor (L.infProj n)) B : L.OrbitSet n) = Quotient.mk _ A :=
  ((quotient_deckSetoidFor_eq_iff (L.infProj n) A B).mpr ⟨d, hd⟩).symm

private lemma pieceVertexEquiv_proj_eq_of_mem_fundDom (L : InfiniteLatticeTower) (n : ℕ)
    (i : Fin L.toCoveringRGTTower.b) {x : L.VInf}
    (hx : ((L.infProj (n + 1)).toVertex x).1 ∈ V(L.toCoveringRGTTower.fundDom n i)) :
    (L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv (i, (L.infProj n).toVertex x) =
      (L.infProj (n + 1)).toVertex x := by
  let hPart := L.toCoveringRGTTower.fundDomPartition n
  let hFD := hPart.isFundamentalDomain i
  let w₁ : V(L.toCoveringRGTTower.fundDom n i) :=
    hFD.vertexEquiv.symm ((L.infProj n).toVertex x)
  let w₂ : V(L.toCoveringRGTTower.fundDom n i) :=
    ⟨((L.infProj (n + 1)).toVertex x).1, hx⟩
  have hw_eq : hFD.vertexEquiv w₁ = hFD.vertexEquiv w₂ := by
    rw [Equiv.apply_symm_apply, FundamentalDomain.vertexEquiv_apply]
    have hcomp := congrArg (fun φ ↦ φ.toVertex x) (L.infProj_comp (Nat.le_succ n))
    exact hcomp.symm
  have hw12 : w₁ = w₂ := hFD.vertexEquiv.injective hw_eq
  apply Subtype.ext
  rw [FundamentalDomainPartition.pieceVertexEquiv_apply]
  exact congrArg Subtype.val hw12

/-- Injectivity of `localOrbitEmbed`: a piece index `i` and level-`n` orbit `[A]_n` uniquely
determine a piece-local level-`(n + 1)` orbit `[A]_{n+1}` by fundamental-domain injectivity and
connected covering rigidity (`deck_proj_succ_of_point`). -/
theorem localOrbitEmbed_injective (L : InfiniteLatticeTower) (n : ℕ) :
    Injective (L.localOrbitEmbed n) := by
  intro u₁ u₂ h
  have hi : (L.localOrbitEmbed n u₁).1 = (L.localOrbitEmbed n u₂).1 := congrArg Prod.fst h
  have hproj : L.orbitProj (Nat.le_succ n) u₁.1 = L.orbitProj (Nat.le_succ n) u₂.1 :=
    congrArg Prod.snd h
  obtain ⟨_, A₁, hA₁, hmem₁⟩ := L.localOrbitEmbed_spec n u₁
  obtain ⟨_, A₂, hA₂, hmem₂⟩ := L.localOrbitEmbed_spec n u₂
  rw [← hi] at hmem₂
  set i := (L.localOrbitEmbed n u₁).1
  apply Subtype.ext
  rw [← hA₁, ← hA₂] at hproj ⊢
  rw [L.orbitProj_mk, L.orbitProj_mk] at hproj
  obtain ⟨d, hd⟩ := (quotient_deckSetoidFor_eq_iff (L.infProj n) A₁ A₂).mp hproj
  obtain ⟨x₀, hx₀⟩ := A₁.2
  have hdx₀_mem : d.1.toIso.vertexEquiv x₀ ∈ A₂.1 := by
    rw [hd, Finset.mem_map]
    exact ⟨x₀, hx₀, rfl⟩
  have hdeck_n : (L.infProj n).toVertex (d.1.toIso.vertexEquiv x₀) =
      (L.infProj n).toVertex x₀ :=
    congrArg (fun φ ↦ φ.toVertex x₀) d.2
  have hu₁ := L.pieceVertexEquiv_proj_eq_of_mem_fundDom n i (hmem₁ x₀ hx₀)
  have hu₂ := L.pieceVertexEquiv_proj_eq_of_mem_fundDom n i (hmem₂ _ hdx₀_mem)
  have hfix : (L.infProj (n + 1)).toVertex (d.1.toIso.vertexEquiv x₀) =
      (L.infProj (n + 1)).toVertex x₀ := by
    rw [← hu₂, hdeck_n, hu₁]
  exact (quotient_deckSetoidFor_eq_iff (L.infProj (n + 1)) A₁ A₂).mpr
    ⟨⟨d.1, L.deck_proj_succ_of_point n d x₀ hfix⟩, hd⟩

/-- Exact matching of interaction energies between a local orbit `u ∈ S_{n+1}^loc` under `σ` and
its image `localOrbitEmbed n u = (i, [A]_n)` under the piece restriction `σ_{Q_i^{n+1}}`. -/
theorem orbitEnergy_localOrbitEmbed (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt (n + 1)))
    (u : {O : L.OrbitSet (n + 1) // L.IsLocalOrbit n O}) :
    L.orbitEnergy hΦ_sym n
        (L.toCoveringRGTTower.restrictToPiece n (L.localOrbitEmbed n u).1 σ)
        (L.localOrbitEmbed n u).2 =
      L.orbitEnergy hΦ_sym (n + 1) σ u.1 := by
  obtain ⟨h2, A, hA, hmem⟩ := L.localOrbitEmbed_spec n u
  rw [h2, ← hA, L.orbitProj_mk, L.orbitEnergy_mk, L.orbitEnergy_mk]
  congr 1
  ext x
  rw [L.restrictPullback_apply, L.restrictPullback_apply, CoveringRGTTower.restrictToPiece_apply,
    L.pieceVertexEquiv_proj_eq_of_mem_fundDom n (L.localOrbitEmbed n u).1 (hmem x.1 x.2)]

/-- Diameter tail sum `∑_{Γ ∋ 0, diam(Γ) > r} ‖Φ_Γ‖_∞` at shell distance `r : ℕ`. -/
noncomputable def shellTailSum (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) (r : ℕ) : ℝ :=
  ∑' Γ : {Γ : Finset L.VInf // L.origin ∈ Γ},
    if r < L.subsetDiam Γ.1 then Φ.supNorm Γ.1 else 0

theorem shellTailSum_def (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) (r : ℕ) :
    L.shellTailSum Φ r =
      ∑' Γ : {Γ : Finset L.VInf // L.origin ∈ Γ},
        if r < L.subsetDiam Γ.1 then Φ.supNorm Γ.1 else 0 := by rfl

theorem shellTailSum_nonneg (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) (r : ℕ) :
    0 ≤ L.shellTailSum Φ r :=
  tsum_nonneg fun Γ ↦ by
    split_ifs
    · exact Φ.supNorm_nonneg Γ.1
    · exact le_rfl

private abbrev Rooted (L : InfiniteLatticeTower) : Type _ :=
  {Γ : Finset L.VInf // L.origin ∈ Γ}

/-- Under linear diameter decay `∑_{Γ ∋ 0} diam(Γ) · ‖Φ_Γ‖_∞ < ∞`, the shell tail sums are
summable over `r ∈ ℕ` and satisfy
`∑_{r=0}^∞ shellTailSum Φ r = ∑_{Γ ∋ 0} diam(Γ) · ‖Φ_Γ‖_∞`. -/
theorem summable_shellTailSum_and_tsum (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_diam : Φ.HasLinearDiamDecay L.subsetDiam L.origin) :
    Summable (L.shellTailSum Φ) ∧
      (∑' r : ℕ, L.shellTailSum Φ r) =
        ∑' Γ : {Γ : Finset L.VInf // L.origin ∈ Γ},
          (L.subsetDiam Γ.1 : ℝ) * Φ.supNorm Γ.1 := by
  rw [Interaction.hasLinearDiamDecay_def] at hΦ_diam
  let g : Rooted L × ℕ → ℝ := fun p ↦
    if p.2 < L.subsetDiam p.1.1 then Φ.supNorm p.1.1 else 0
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦ by
    dsimp only [g]
    split_ifs
    · exact Φ.supNorm_nonneg p.1.1
    · exact le_rfl
  have hg_row : ∀ Γ : Rooted L,
      Summable (fun r : ℕ ↦ g (Γ, r)) ∧
        (∑' r : ℕ, g (Γ, r)) = (L.subsetDiam Γ.1 : ℝ) * Φ.supNorm Γ.1 := by
    intro Γ
    have hsupp : ∀ r : ℕ, r ∉ Finset.range (L.subsetDiam Γ.1) → g (Γ, r) = 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      dsimp only [g]
      simp [hr]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    have hval : ∀ r ∈ Finset.range (L.subsetDiam Γ.1), g (Γ, r) = Φ.supNorm Γ.1 := by
      intro r hr
      dsimp only [g]
      simp [Finset.mem_range.mp hr]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg_sum : Summable g := by
    refine (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun Γ ↦ (hg_row Γ).1, ?_⟩
    exact hΦ_diam.congr fun Γ ↦ ((hg_row Γ).2).symm
  have hg_swap : Summable (g ∘ Prod.swap) := (Equiv.prodComm ℕ (Rooted L)).summable_iff.mpr hg_sum
  have hshell_sum : Summable (L.shellTailSum Φ) := by
    have h1 := ((summable_prod_of_nonneg fun p ↦ hg_nonneg p.swap).mp hg_swap).2
    exact h1.congr fun r ↦ by rfl
  refine ⟨hshell_sum, ?_⟩
  calc (∑' r : ℕ, L.shellTailSum Φ r)
      = ∑' p : ℕ × Rooted L, g p.swap := (hg_swap.tsum_prod).symm
    _ = ∑' p : Rooted L × ℕ, g p := (Equiv.prodComm ℕ (Rooted L)).tsum_eq g
    _ = ∑' Γ : Rooted L, ∑' r : ℕ, g (Γ, r) := hg_sum.tsum_prod
    _ = ∑' Γ : Rooted L, (L.subsetDiam Γ.1 : ℝ) * Φ.supNorm Γ.1 :=
        tsum_congr fun Γ ↦ (hg_row Γ).2

private abbrev BadTriple (L : InfiniteLatticeTower) (n : ℕ) : Type _ :=
  Fin L.toCoveringRGTTower.b × L.toCoveringRGTTower.VAt n × Rooted L

private noncomputable def fTriple (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) (n : ℕ)
    (t : BadTriple L n) : ℝ :=
  if L.pieceBoundaryDist n t.1 t.2.1 < L.subsetDiam t.2.2.1 then Φ.supNorm t.2.2.1 else 0

private lemma fTriple_nonneg (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) (n : ℕ)
    (t : BadTriple L n) : 0 ≤ fTriple L Φ n t := by
  dsimp only [fTriple]
  split_ifs
  · exact Φ.supNorm_nonneg t.2.2.1
  · exact le_rfl

private lemma summable_badTriple_supNorm (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (n : ℕ) :
    Summable (fTriple L Φ n) := by
  rw [Interaction.isAbsSummable_def] at hΦ_sum
  have hinner : ∀ (i : Fin L.toCoveringRGTTower.b) (x : L.toCoveringRGTTower.VAt n),
      Summable (fun Γ : Rooted L ↦ fTriple L Φ n (i, x, Γ)) := by
    intro i x
    refine Summable.of_nonneg_of_le (fun Γ ↦ fTriple_nonneg L Φ n (i, x, Γ)) (fun Γ ↦ ?_) hΦ_sum
    dsimp only [fTriple]
    split_ifs
    · exact le_rfl
    · exact Φ.supNorm_nonneg Γ.1
  have hmid : ∀ i : Fin L.toCoveringRGTTower.b,
      Summable (fun p : L.toCoveringRGTTower.VAt n × Rooted L ↦ fTriple L Φ n (i, p)) := by
    intro i
    exact (summable_prod_of_nonneg fun p ↦ fTriple_nonneg L Φ n (i, p)).mpr
      ⟨fun x ↦ hinner i x, Summable.of_finite⟩
  exact (summable_prod_of_nonneg (fTriple_nonneg L Φ n)).mpr ⟨hmid, Summable.of_finite⟩

private lemma tsum_badTriple_supNorm_le (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin)
    (hΦ_diam : Φ.HasLinearDiamDecay L.subsetDiam L.origin)
    {C_bnd α_bnd : ℝ} (hC_bnd : 0 < C_bnd)
    (hshell : ∀ (n : ℕ) (i : Fin L.toCoveringRGTTower.b) (r : ℕ),
      (((Finset.univ.filter fun x : L.toCoveringRGTTower.VAt n ↦
          L.pieceBoundaryDist n i x = r).card : ℝ)) ≤
        C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1))
    (n : ℕ) :
    (∑' t : BadTriple L n, fTriple L Φ n t) ≤
      (L.toCoveringRGTTower.b : ℝ) * C_bnd *
        ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) *
        (∑' r : ℕ, L.shellTailSum Φ r) := by
  classical
  have hsum_all := summable_badTriple_supNorm L hΦ_sum n
  have hsum_tail := (L.summable_shellTailSum_and_tsum hΦ_diam).1
  have hmid : ∀ i : Fin L.toCoveringRGTTower.b,
      Summable (fun p : L.toCoveringRGTTower.VAt n × Rooted L ↦ fTriple L Φ n (i, p)) :=
    ((summable_prod_of_nonneg (fTriple_nonneg L Φ n)).mp hsum_all).1
  rw [hsum_all.tsum_prod, tsum_fintype]
  have hpiece : ∀ i : Fin L.toCoveringRGTTower.b,
      (∑' p : L.toCoveringRGTTower.VAt n × Rooted L, fTriple L Φ n (i, p)) ≤
        C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) *
          (∑' r : ℕ, L.shellTailSum Φ r) := by
    intro i
    rw [(hmid i).tsum_prod, tsum_fintype]
    have hrow : ∀ x : L.toCoveringRGTTower.VAt n,
        (∑' Γ : Rooted L, fTriple L Φ n (i, x, Γ)) =
          L.shellTailSum Φ (L.pieceBoundaryDist n i x) := fun _ ↦ rfl
    simp_rw [hrow]
    let Rset : Finset ℕ := Finset.univ.image (L.pieceBoundaryDist n i)
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun x _ ↦ Finset.mem_image_of_mem (L.pieceBoundaryDist n i) (Finset.mem_univ x))]
    have hfib : ∀ r ∈ Rset,
        (∑ x ∈ Finset.univ.filter (fun x ↦ L.pieceBoundaryDist n i x = r),
          L.shellTailSum Φ (L.pieceBoundaryDist n i x)) ≤
        C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) * L.shellTailSum Φ r := by
      intro r _
      have hconst : ∀ x ∈ Finset.univ.filter (fun x ↦ L.pieceBoundaryDist n i x = r),
          L.shellTailSum Φ (L.pieceBoundaryDist n i x) = L.shellTailSum Φ r :=
        fun x hx ↦ congrArg (L.shellTailSum Φ) (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hshell n i r) (L.shellTailSum_nonneg Φ r)
    calc (∑ r ∈ Rset, ∑ x ∈ Finset.univ.filter (fun x ↦ L.pieceBoundaryDist n i x = r),
            L.shellTailSum Φ (L.pieceBoundaryDist n i x))
        ≤ ∑ r ∈ Rset,
            C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) * L.shellTailSum Φ r :=
          Finset.sum_le_sum hfib
      _ = C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) *
            ∑ r ∈ Rset, L.shellTailSum Φ r := by
          rw [← Finset.mul_sum]
      _ ≤ C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) *
            (∑' r : ℕ, L.shellTailSum Φ r) := by
          refine mul_le_mul_of_nonneg_left
            (hsum_tail.sum_le_tsum Rset fun r _ ↦ L.shellTailSum_nonneg Φ r) ?_
          exact mul_nonneg hC_bnd.le
            (pow_nonneg (Real.rpow_nonneg L.toCoveringRGTTower.b_cast_pos.le _) _)
  calc (∑ i : Fin L.toCoveringRGTTower.b,
          ∑' p : L.toCoveringRGTTower.VAt n × Rooted L, fTriple L Φ n (i, p))
      ≤ ∑ _i : Fin L.toCoveringRGTTower.b,
          C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) *
            (∑' r : ℕ, L.shellTailSum Φ r) :=
        Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = (L.toCoveringRGTTower.b : ℝ) * C_bnd *
          ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) *
          (∑' r : ℕ, L.shellTailSum Φ r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private noncomputable def bndOrbitToTriple (L : InfiniteLatticeTower) (n : ℕ)
    (v : {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O}) : BadTriple L n := by
  let A : {S : Finset L.VInf // S.Nonempty} := Quotient.out v.1
  let z : L.VInf := A.2.choose
  let u : L.toCoveringRGTTower.VAt (n + 1) := (L.infProj (n + 1)).toVertex z
  let ix : Fin L.toCoveringRGTTower.b × L.toCoveringRGTTower.VAt n :=
    (L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u
  have hzu : (L.infProj (n + 1)).toVertex z =
      (L.infProj (n + 1)).toVertex (L.liftVertex (n + 1) u) :=
    (L.infProj_liftVertex (n + 1) u).symm
  let d : deckSubgroup (L.infProj (n + 1)) :=
    (L.deck_fiber_transitive (n + 1) z (L.liftVertex (n + 1) u) hzu).choose
  let gd : L.InfSym := (L.deck_in_infSym_smul (n + 1) d).choose
  let g : L.InfSym := (L.shiftToLift (n + 1) u)⁻¹ * gd
  have h0 : L.origin ∈ L.translateFinset g A.1 := by
    rw [L.mem_translateFinset_iff]
    refine ⟨z, A.2.choose_spec, ?_⟩
    have hd : d.1.toIso.vertexEquiv z = L.liftVertex (n + 1) u :=
      (L.deck_fiber_transitive (n + 1) z (L.liftVertex (n + 1) u) hzu).choose_spec
    have hgd := (L.deck_in_infSym_smul (n + 1) d).choose_spec z
    dsimp only [g]
    rw [mul_smul, ← hgd, hd, ← L.shiftToLift_origin (n + 1) u, inv_smul_smul]
  exact (ix.1, ix.2, ⟨L.translateFinset g A.1, h0⟩)

private noncomputable def recoverOrbit (L : InfiniteLatticeTower) (n : ℕ)
    (t : BadTriple L n) : L.OrbitSet (n + 1) :=
  let u := (L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv (t.1, t.2.1)
  Quotient.mk _ ⟨L.translateFinset (L.shiftToLift (n + 1) u) t.2.2.1,
    L.translateFinset_nonempty ⟨L.origin, t.2.2.2⟩⟩

private lemma bndOrbitToTriple_spec (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ) :
    Injective (bndOrbitToTriple L n) ∧
    ∀ v : {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O},
      fTriple L Φ n (bndOrbitToTriple L n v) = L.orbitSupNorm hΦ_sym (n + 1) v.1 := by
  have hleft : ∀ v : {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O},
      recoverOrbit L n (bndOrbitToTriple L n v) = v.1 := by
    intro v
    dsimp only [bndOrbitToTriple, recoverOrbit]
    let A : {S : Finset L.VInf // S.Nonempty} := Quotient.out v.1
    let z : L.VInf := A.2.choose
    let u : L.toCoveringRGTTower.VAt (n + 1) := (L.infProj (n + 1)).toVertex z
    have hzu : (L.infProj (n + 1)).toVertex z =
        (L.infProj (n + 1)).toVertex (L.liftVertex (n + 1) u) :=
      (L.infProj_liftVertex (n + 1) u).symm
    let d : deckSubgroup (L.infProj (n + 1)) :=
      (L.deck_fiber_transitive (n + 1) z (L.liftVertex (n + 1) u) hzu).choose
    let gd : L.InfSym := (L.deck_in_infSym_smul (n + 1) d).choose
    have hgd : ∀ w : L.VInf, d.1.toIso.vertexEquiv w = gd • w :=
      (L.deck_in_infSym_smul (n + 1) d).choose_spec
    let g : L.InfSym := (L.shiftToLift (n + 1) u)⁻¹ * gd
    have hu_eq : (L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv
        (((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u).1,
         ((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u).2) = u := by
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    have hset : L.translateFinset (L.shiftToLift (n + 1) u) (L.translateFinset g A.1) =
        A.1.map d.1.toIso.vertexEquiv.toEmbedding := by
      refine Finset.ext fun w ↦ ?_
      rw [L.mem_translateFinset_iff, Finset.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨w₁, hw₁, hw₁w⟩
        rcases (L.mem_translateFinset_iff g A.1 w₁).mp hw₁ with ⟨a, ha, haw₁⟩
        refine ⟨a, ha, ?_⟩
        simp only [Equiv.toEmbedding_apply, hgd a]
        rw [← hw₁w, ← haw₁]
        dsimp only [g]
        rw [← mul_smul, mul_inv_cancel_left]
      · rintro ⟨a, ha, haw⟩
        simp only [Equiv.toEmbedding_apply, hgd a] at haw
        refine ⟨g • a, (L.mem_translateFinset_iff g A.1 _).mpr ⟨a, ha, rfl⟩, ?_⟩
        dsimp only [g]
        rw [← mul_smul, mul_inv_cancel_left, haw]
    have h0 : L.origin ∈ L.translateFinset g A.1 :=
      (bndOrbitToTriple L n v).2.2.2
    let B : {S : Finset L.VInf // S.Nonempty} :=
      ⟨L.translateFinset (L.shiftToLift (n + 1) u) (L.translateFinset g A.1),
       L.translateFinset_nonempty ⟨L.origin, h0⟩⟩
    have hmk : (Quotient.mk (deckSetoidFor (L.infProj (n + 1))) B : L.OrbitSet (n + 1)) = v.1 :=
      (L.orbit_mk_eq_of_map_deck (n + 1) A B d hset).trans (Quotient.out_eq v.1)
    change (Quotient.mk (deckSetoidFor (L.infProj (n + 1)))
        ⟨L.translateFinset (L.shiftToLift (n + 1)
            ((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv
              (((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u).1,
               ((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u).2)))
          (L.translateFinset g A.1),
         L.translateFinset_nonempty ⟨L.origin, h0⟩⟩ : L.OrbitSet (n + 1)) = v.1
    generalize
      (L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv
        (((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u).1,
         ((L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u).2) = u' at hu_eq ⊢
    subst hu_eq
    exact hmk
  refine ⟨fun v₁ v₂ h ↦ Subtype.ext ?_, fun v ↦ ?_⟩
  · rw [← hleft v₁, ← hleft v₂, h]
  · let A : {S : Finset L.VInf // S.Nonempty} := Quotient.out v.1
    let z : L.VInf := A.2.choose
    have hz : z ∈ A.1 := A.2.choose_spec
    let u : L.toCoveringRGTTower.VAt (n + 1) := (L.infProj (n + 1)).toVertex z
    let ix := (L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv.symm u
    have hu_piece :
        (L.toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv (ix.1, ix.2) = u := by
      dsimp only [ix]
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    have hu_mem : u.1 ∈ V(L.toCoveringRGTTower.fundDom n ix.1) := by
      rw [← hu_piece, FundamentalDomainPartition.pieceVertexEquiv_apply]
      exact (((L.toCoveringRGTTower.fundDomPartition n).isFundamentalDomain ix.1
        |>.vertexEquiv.symm ix.2)).2
    have hnot_loc : ¬ ∀ w ∈ A.1,
        ((L.infProj (n + 1)).toVertex w).1 ∈ V(L.toCoveringRGTTower.fundDom n ix.1) := by
      intro hall
      apply v.2
      rw [← Quotient.out_eq v.1, L.isLocalOrbit_mk_iff]
      exact ⟨ix.1, hall⟩
    push Not at hnot_loc
    obtain ⟨w, hwA, hw_not⟩ := hnot_loc
    let u₂ : L.toCoveringRGTTower.VAt (n + 1) := (L.infProj (n + 1)).toVertex w
    have hlt_bnd : L.pieceBoundaryDist n ix.1 ix.2 <
        graphDist (L.toCoveringRGTTower.graph (n + 1)) u.1 u₂.1 := by
      rw [L.pieceBoundaryDist_def, hu_piece]
      exact setDist_vertexBoundary_lt_graphDist hu_mem ⟨u₂.2, hw_not⟩
        ((L.toCoveringRGTTower.connected (n + 1)).reachable u.2 u₂.2)
    have hproj_dist : graphDist (L.toCoveringRGTTower.graph (n + 1)) u.1 u₂.1 ≤
        graphDist L.infGraph z.1 w.1 :=
      (L.infProj (n + 1)).graphDist_le z.2 w.2 ((L.infConnected).reachable z.2 w.2)
    have hdiam_le : graphDist L.infGraph z.1 w.1 ≤ L.subsetDiam A.1 := by
      rw [L.subsetDiam_def]
      exact graphDist_le_graphDiam (A.1.finite_toSet.image Subtype.val)
        ⟨z, hz, rfl⟩ ⟨w, hwA, rfl⟩
    have hlt : L.pieceBoundaryDist n (bndOrbitToTriple L n v).1 (bndOrbitToTriple L n v).2.1 <
        L.subsetDiam (bndOrbitToTriple L n v).2.2.1 := by
      change L.pieceBoundaryDist n ix.1 ix.2 < L.subsetDiam (L.translateFinset _ A.1)
      rw [L.subsetDiam_translateFinset]
      exact hlt_bnd.trans_le (hproj_dist.trans hdiam_le)
    dsimp only [fTriple]
    simp only [hlt, ↓reduceIte]
    change Φ.supNorm (L.translateFinset _ A.1) = L.orbitSupNorm hΦ_sym (n + 1) v.1
    rw [L.supNorm_translateFinset hΦ_sym, ← Quotient.out_eq v.1, L.orbitSupNorm_mk]

private noncomputable def missingFiberEquiv (L : InfiniteLatticeTower) (n : ℕ)
    (O₀ : L.OrbitSet n) :
    {i : Fin L.toCoveringRGTTower.b // (i, O₀) ∉ Set.range (L.localOrbitEmbed n)} ≃
      {O : L.OrbitSet (n + 1) //
        L.orbitProj (Nat.le_succ n) O = O₀ ∧ ¬ L.IsLocalOrbit n O} := by
  classical
  let b := L.toCoveringRGTTower.b
  let Fib := {O : L.OrbitSet (n + 1) // L.orbitProj (Nat.le_succ n) O = O₀}
  have hcard_fib : Nat.card Fib = b := by
    have hc := L.orbitProj_fiber_card (Nat.le_succ n) O₀
    have hsub : n + 1 - n = 1 := by omega
    rwa [hsub, pow_one] at hc
  have hfin_fib : Finite Fib := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard_fib]
    exact L.toCoveringRGTTower.b_pos.ne'
  have _ : Fintype Fib := Fintype.ofFinite Fib
  have hcard_eq_b : Fintype.card Fib = b := by
    rw [← Nat.card_eq_fintype_card, hcard_fib]
  let Floc := Finset.univ.filter fun u : Fib ↦ L.IsLocalOrbit n u.1
  let Fbnd := Finset.univ.filter fun u : Fib ↦ ¬ L.IsLocalOrbit n u.1
  let Iloc := Finset.univ.filter fun i : Fin b ↦ (i, O₀) ∈ Set.range (L.localOrbitEmbed n)
  let Ibnd := Finset.univ.filter fun i : Fin b ↦ (i, O₀) ∉ Set.range (L.localOrbitEmbed n)
  have hbij_loc : Floc.card = Iloc.card := by
    refine Finset.card_bij (fun u hu ↦ (L.localOrbitEmbed n ⟨u.1, (Finset.mem_filter.mp hu).2⟩).1)
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun i hi ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, ?_⟩⟩
      exact Prod.ext rfl (u.2)
    · have hemb : L.localOrbitEmbed n ⟨u₁.1, (Finset.mem_filter.mp hu₁).2⟩ =
          L.localOrbitEmbed n ⟨u₂.1, (Finset.mem_filter.mp hu₂).2⟩ :=
        Prod.ext h (u₁.2.trans u₂.2.symm)
      have hu12 := L.localOrbitEmbed_injective n hemb
      exact Subtype.ext
        (congrArg (fun w : {O : L.OrbitSet (n + 1) // L.IsLocalOrbit n O} ↦ w.1) hu12)
    · obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hi).2
      have hw_proj : L.orbitProj (Nat.le_succ n) w.1 = O₀ := congrArg Prod.snd hw
      have hw_fst : (L.localOrbitEmbed n w).1 = i := congrArg Prod.fst hw
      exact ⟨⟨w.1, hw_proj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, hw_fst⟩
  have hsum_F : Floc.card + Fbnd.card = b :=
    (Finset.card_filter_add_card_filter_not (fun u : Fib ↦ L.IsLocalOrbit n u.1)).trans
      (by rw [Finset.card_univ, hcard_eq_b])
  have hsum_I : Iloc.card + Ibnd.card = b :=
    (Finset.card_filter_add_card_filter_not
      (fun i : Fin b ↦ (i, O₀) ∈ Set.range (L.localOrbitEmbed n))).trans
      (by rw [Finset.card_univ, Fintype.card_fin])
  have hcard_bnd : Ibnd.card = Fbnd.card := by omega
  let eSub1 : {i : Fin b // (i, O₀) ∉ Set.range (L.localOrbitEmbed n)} ≃ Ibnd :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eSub2 : Fbnd ≃
      {O : L.OrbitSet (n + 1) // L.orbitProj (Nat.le_succ n) O = O₀ ∧ ¬ L.IsLocalOrbit n O} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1, u.2, (Finset.mem_filter.mp hu).2⟩
      invFun := fun ⟨O, hproj, hbnd⟩ ↦
        ⟨⟨O, hproj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbnd⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact eSub1.trans ((Fintype.equivOfCardEq (by simp [hcard_bnd])).trans eSub2)

private noncomputable def missingPairEquivBndOrbit (L : InfiniteLatticeTower) (n : ℕ) :
    {p : Fin L.toCoveringRGTTower.b × L.OrbitSet n // p ∉ Set.range (L.localOrbitEmbed n)} ≃
      {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O} :=
  let eLeft :
      {p : Fin L.toCoveringRGTTower.b × L.OrbitSet n // p ∉ Set.range (L.localOrbitEmbed n)} ≃
        Σ O₀ : L.OrbitSet n,
          {i : Fin L.toCoveringRGTTower.b // (i, O₀) ∉ Set.range (L.localOrbitEmbed n)} :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.2, ⟨p.1, hp⟩⟩
      invFun := fun ⟨O₀, ⟨i, hi⟩⟩ ↦ ⟨(i, O₀), hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let eRight :
      (Σ O₀ : L.OrbitSet n,
        {O : L.OrbitSet (n + 1) // L.orbitProj (Nat.le_succ n) O = O₀ ∧ ¬ L.IsLocalOrbit n O}) ≃
      {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O} :=
    { toFun := fun ⟨_, ⟨O, _, hbnd⟩⟩ ↦ ⟨O, hbnd⟩
      invFun := fun ⟨O, hbnd⟩ ↦ ⟨L.orbitProj (Nat.le_succ n) O, ⟨O, rfl, hbnd⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  eLeft.trans ((Equiv.sigmaCongrRight (missingFiberEquiv L n)).trans eRight)

private lemma orbitSupNorm_missingPairEquivBndOrbit (L : InfiniteLatticeTower)
    {Φ : Interaction L.VInf} (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ)
    (v : {p : Fin L.toCoveringRGTTower.b × L.OrbitSet n // p ∉ Set.range (L.localOrbitEmbed n)}) :
    L.orbitSupNorm hΦ_sym (n + 1) (missingPairEquivBndOrbit L n v).1 =
      L.orbitSupNorm hΦ_sym n v.1.2 := by
  have hproj_norm : ∀ O : L.OrbitSet (n + 1),
      L.orbitSupNorm hΦ_sym n (L.orbitProj (Nat.le_succ n) O) =
        L.orbitSupNorm hΦ_sym (n + 1) O := by
    intro O
    induction O using Quotient.inductionOn with
    | h A => rw [L.orbitProj_mk, L.orbitSupNorm_mk, L.orbitSupNorm_mk]
  have hproj_eq : L.orbitProj (Nat.le_succ n) (missingPairEquivBndOrbit L n v).1 = v.1.2 :=
    (missingFiberEquiv L n v.1.2 ⟨v.1.1, v.2⟩).2.1
  rw [← hproj_norm, hproj_eq]

/-- Every absolutely summable `G_∞ × ℤ₂`-invariant interaction `Φ` with linear diameter decay
`∑_{Γ ∋ 0} diam(Γ) · ‖Φ_Γ‖_∞ < ∞` induces a physical inverse-limit Hamiltonian
`H^Φ ∈ 𝒱_phys`. -/
theorem proposition_2_8 (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (hΦ_diam : Φ.HasLinearDiamDecay L.subsetDiam L.origin) :
    L.interactionHamiltonian hΦ_sum hΦ_sym ∈ L.toCoveringRGTTower.PhysicalSubspace := by
  classical
  obtain ⟨C_bnd, α_bnd, hC_bnd, hα0, hα1, hshell_raw⟩ := L.boundary_shell_scaling
  have hshell : ∀ (n : ℕ) (i : Fin L.toCoveringRGTTower.b) (r : ℕ),
      (((Finset.univ.filter fun x : L.toCoveringRGTTower.VAt n ↦
          L.pieceBoundaryDist n i x = r).card : ℝ)) ≤
        C_bnd * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) := by
    intro n i r
    simpa only [L.pieceBoundaryDist_def] using hshell_raw n i r
  obtain ⟨hshell_sum, hshell_tsum⟩ := L.summable_shellTailSum_and_tsum hΦ_diam
  let M : ℝ := ∑' r : ℕ, L.shellTailSum Φ r
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun r ↦ L.shellTailSum_nonneg Φ r
  let C : ℝ := 2 * (L.toCoveringRGTTower.b : ℝ) * C_bnd * (M + 1)
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hb := L.toCoveringRGTTower.b_cast_pos
    positivity
  refine ⟨C, hC_pos, α_bnd, hα0, hα1, fun n ↦ ?_⟩
  have hpow_nonneg : 0 ≤ ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) :=
    pow_nonneg (Real.rpow_nonneg L.toCoveringRGTTower.b_cast_pos.le _) _
  rw [configSupNorm_le_iff (mul_nonneg hC_pos.le hpow_nonneg)]
  intro σ
  rw [CoveringRGTTower.defect_apply, L.interactionHamiltonian_level,
    CoveringRGTTower.pieceSumHamiltonian_apply, L.interactionHamiltonian_level,
    L.interactionLevelHamiltonian_def]
  let f₁ : L.OrbitSet (n + 1) → ℝ := L.orbitEnergy hΦ_sym (n + 1) σ
  let f₂ : Fin L.toCoveringRGTTower.b × L.OrbitSet n → ℝ := fun p ↦
    L.orbitEnergy hΦ_sym n (L.toCoveringRGTTower.restrictToPiece n p.1 σ) p.2
  have hf₁_sum : Summable f₁ := L.summable_orbitEnergy hΦ_sum hΦ_sym (n + 1) σ
  have hf₂_norm_sum : Summable (fun p : Fin L.toCoveringRGTTower.b × L.OrbitSet n ↦
      L.orbitSupNorm hΦ_sym n p.2) :=
    (summable_prod_of_nonneg fun p ↦ L.orbitSupNorm_nonneg hΦ_sym n p.2).mpr
      ⟨fun _ ↦ (L.summable_orbitSupNorm hΦ_sum hΦ_sym n).1, Summable.of_finite⟩
  have hf₂_sum : Summable f₂ := by
    refine Summable.of_norm_bounded hf₂_norm_sum fun p ↦ ?_
    rw [Real.norm_eq_abs]
    exact L.abs_orbitEnergy_le_orbitSupNorm hΦ_sym n _ p.2
  have hpiece_eq : (∑ i : Fin L.toCoveringRGTTower.b,
      L.interactionLevelHamiltonian hΦ_sym n (L.toCoveringRGTTower.restrictToPiece n i σ)) =
      ∑' p : Fin L.toCoveringRGTTower.b × L.OrbitSet n, f₂ p := by
    rw [hf₂_sum.tsum_prod, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ L.interactionLevelHamiltonian_def hΦ_sym n _
  rw [hpiece_eq]
  let Sloc : Set (L.OrbitSet (n + 1)) := {O | L.IsLocalOrbit n O}
  let Sbnd : Set (L.OrbitSet (n + 1)) := Slocᶜ
  let Rloc : Set (Fin L.toCoveringRGTTower.b × L.OrbitSet n) :=
    Set.range (L.localOrbitEmbed n)
  let Rbnd : Set (Fin L.toCoveringRGTTower.b × L.OrbitSet n) := Rlocᶜ
  have hsplit₁ := (hf₁_sum.tsum_subtype_add_tsum_subtype_compl Sloc).symm
  have hsplit₂ := (hf₂_sum.tsum_subtype_add_tsum_subtype_compl Rloc).symm
  let eLoc : Sloc ≃ Rloc := Equiv.ofInjective (L.localOrbitEmbed n) (L.localOrbitEmbed_injective n)
  have hcancel_loc : (∑' u : Sloc, f₁ u.1) = ∑' v : Rloc, f₂ v.1 := by
    rw [← eLoc.tsum_eq]
    refine tsum_congr fun u ↦ ?_
    exact (L.orbitEnergy_localOrbitEmbed hΦ_sym n σ u).symm
  rw [hsplit₁, hsplit₂, hcancel_loc]
  have hdiff : ((∑' v : Rloc, f₂ v.1) + ∑' u : Sbnd, f₁ u.1) -
      ((∑' v : Rloc, f₂ v.1) + ∑' v : Rbnd, f₂ v.1) =
      (∑' u : Sbnd, f₁ u.1) - (∑' v : Rbnd, f₂ v.1) := by ring
  rw [hdiff]
  have hbnd_norm_sum : Summable (fun u : Sbnd ↦ L.orbitSupNorm hΦ_sym (n + 1) u.1) :=
    (L.summable_orbitSupNorm hΦ_sum hΦ_sym (n + 1)).1.comp_injective Subtype.val_injective
  have hrem_norm_sum : Summable (fun v : Rbnd ↦ L.orbitSupNorm hΦ_sym n v.1.2) :=
    hf₂_norm_sum.comp_injective Subtype.val_injective
  have hf₁_bnd_sum : Summable (fun u : Sbnd ↦ f₁ u.1) :=
    hf₁_sum.comp_injective Subtype.val_injective
  have hf₂_bnd_sum : Summable (fun v : Rbnd ↦ f₂ v.1) :=
    hf₂_sum.comp_injective Subtype.val_injective
  have habs₁ : |∑' u : Sbnd, f₁ u.1| ≤
      ∑' u : Sbnd, L.orbitSupNorm hΦ_sym (n + 1) u.1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hf₁_bnd_sum.norm).trans ?_
    exact hf₁_bnd_sum.norm.tsum_le_tsum
      (fun u ↦ by
        rw [Real.norm_eq_abs]
        exact L.abs_orbitEnergy_le_orbitSupNorm hΦ_sym (n + 1) σ u.1)
      hbnd_norm_sum
  have habs₂ : |∑' v : Rbnd, f₂ v.1| ≤
      ∑' u : Sbnd, L.orbitSupNorm hΦ_sym (n + 1) u.1 := by
    have hle : |∑' v : Rbnd, f₂ v.1| ≤
        ∑' v : Rbnd, L.orbitSupNorm hΦ_sym n v.1.2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hf₂_bnd_sum.norm).trans ?_
      exact hf₂_bnd_sum.norm.tsum_le_tsum
        (fun v ↦ by
          rw [Real.norm_eq_abs]
          exact L.abs_orbitEnergy_le_orbitSupNorm hΦ_sym n _ v.1.2)
        hrem_norm_sum
    refine hle.trans_eq ?_
    have heq_equiv : (∑' v : Rbnd, L.orbitSupNorm hΦ_sym n v.1.2) =
        ∑' v : Rbnd,
          L.orbitSupNorm hΦ_sym (n + 1) (missingPairEquivBndOrbit L n v).1 :=
      tsum_congr fun v ↦ (orbitSupNorm_missingPairEquivBndOrbit L hΦ_sym n v).symm
    rw [heq_equiv]
    exact (missingPairEquivBndOrbit L n).tsum_eq
      (fun u : {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O} ↦
        L.orbitSupNorm hΦ_sym (n + 1) u.1)
  obtain ⟨hinj_tri, hval_tri⟩ := bndOrbitToTriple_spec L hΦ_sym n
  have hbnd_le_triple : (∑' u : Sbnd, L.orbitSupNorm hΦ_sym (n + 1) u.1) ≤
      ∑' t : BadTriple L n, fTriple L Φ n t := by
    have hcongr : (fun u : {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O} ↦
        L.orbitSupNorm hΦ_sym (n + 1) u.1) =
        fun u ↦ fTriple L Φ n (bndOrbitToTriple L n u) :=
      funext fun u ↦ (hval_tri u).symm
    change (∑' u : {O : L.OrbitSet (n + 1) // ¬ L.IsLocalOrbit n O},
        L.orbitSupNorm hΦ_sym (n + 1) u.1) ≤ _
    rw [hcongr]
    exact tsum_comp_le_tsum_of_inj (summable_badTriple_supNorm L hΦ_sum n)
      (fTriple_nonneg L Φ n) hinj_tri
  have htriple_le := tsum_badTriple_supNorm_le L hΦ_sum hΦ_diam hC_bnd hshell n
  have hbnd_bound : (∑' u : Sbnd, L.orbitSupNorm hΦ_sym (n + 1) u.1) ≤
      (L.toCoveringRGTTower.b : ℝ) * C_bnd *
        ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) * M :=
    hbnd_le_triple.trans htriple_le
  calc |(∑' u : Sbnd, f₁ u.1) - (∑' v : Rbnd, f₂ v.1)|
      ≤ |∑' u : Sbnd, f₁ u.1| + |∑' v : Rbnd, f₂ v.1| := abs_sub _ _
    _ ≤ (∑' u : Sbnd, L.orbitSupNorm hΦ_sym (n + 1) u.1) +
          (∑' u : Sbnd, L.orbitSupNorm hΦ_sym (n + 1) u.1) :=
        add_le_add habs₁ habs₂
    _ ≤ 2 * ((L.toCoveringRGTTower.b : ℝ) * C_bnd *
          ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) * M) := by
        linarith
    _ ≤ C * ((L.toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1) := by
        dsimp only [C]
        have hbC : 0 ≤ 2 * (L.toCoveringRGTTower.b : ℝ) * C_bnd := by
          have := L.toCoveringRGTTower.b_cast_pos
          positivity
        nlinarith

/-! ### DLR Gibbs Specification and Infinite-Volume Block-Spin RGT -/

/-- Finite-volume conditional Hamiltonian `H_Δ^Φ(τ | η) = ∑_{Γ : Γ ∩ Δ ≠ ∅} Φ_Γ(τ_Δ η_{Δᶜ})`
for the DLR local specification on `Δ ⊂ V(Λ_∞)` with boundary configuration `η`. -/
noncomputable def dlrBoundaryHamiltonian (L : InfiniteLatticeTower) (Φ : Interaction L.VInf)
    (Δ : Finset L.VInf) (η : SpinConfig L.VInf) (τ : Δ → Bool) : ℝ :=
  ∑' Γ : {Γ : Finset L.VInf // (Γ ∩ Δ).Nonempty},
    Φ.potential Γ.1 (fun x ↦ spliceFinsetConfig Δ η τ x.1)

theorem dlrBoundaryHamiltonian_def (L : InfiniteLatticeTower) (Φ : Interaction L.VInf)
    (Δ : Finset L.VInf) (η : SpinConfig L.VInf) (τ : Δ → Bool) :
    L.dlrBoundaryHamiltonian Φ Δ η τ =
      ∑' Γ : {Γ : Finset L.VInf // (Γ ∩ Δ).Nonempty},
        Φ.potential Γ.1 (fun x ↦ spliceFinsetConfig Δ η τ x.1) := by rfl

/-- Absolute summability of the conditional Hamiltonian series over `{Γ : Γ ∩ Δ ≠ ∅}` for every
absolutely summable symmetric interaction `Φ ∈ ℬ¹`. -/
theorem summable_dlrBoundaryHamiltonian (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (Δ : Finset L.VInf) (η : SpinConfig L.VInf) (τ : Δ → Bool) :
    Summable fun Γ : {Γ : Finset L.VInf // (Γ ∩ Δ).Nonempty} ↦
      Φ.potential Γ.1 (fun x ↦ spliceFinsetConfig Δ η τ x.1) := by
  let Sig := Σ x : Δ, {Γ : Finset L.VInf // x.1 ∈ Γ}
  have hsig_sum : Summable (fun p : Sig ↦ Φ.supNorm p.2.1) := by
    refine (summable_sigma_of_nonneg fun p : Sig ↦ Φ.supNorm_nonneg p.2.1).mpr
      ⟨fun x ↦ ?_, Summable.of_finite⟩
    have hx := (L.isAbsSummable_at_all_sites hΦ_sum hΦ_sym x.1).1
    rwa [Interaction.isAbsSummable_def] at hx
  let ι : {Γ : Finset L.VInf // (Γ ∩ Δ).Nonempty} → Sig := fun Γ ↦
    let z := Γ.2.choose
    have hz : z ∈ Γ.1 ∧ z ∈ Δ := Finset.mem_inter.mp Γ.2.choose_spec
    ⟨⟨z, hz.2⟩, ⟨Γ.1, hz.1⟩⟩
  have hι_inj : Injective ι := by
    intro Γ₁ Γ₂ h
    exact Subtype.ext (congrArg (fun p : Sig ↦ p.2.1) h)
  have hsup_sum : Summable (fun Γ : {Γ : Finset L.VInf // (Γ ∩ Δ).Nonempty} ↦ Φ.supNorm Γ.1) :=
    hsig_sum.comp_injective hι_inj
  refine Summable.of_norm_bounded hsup_sum fun Γ ↦ ?_
  rw [Real.norm_eq_abs]
  exact Φ.abs_potential_le_supNorm Γ.1 _

/-- Conditional Boltzmann probability mass function `γ_Δ^Φ(τ | η)` on `Ω_Δ = (Δ → Bool)` given
boundary configuration `η`. -/
noncomputable def dlrSpecPMF (L : InfiniteLatticeTower) (Φ : Interaction L.VInf)
    (Δ : Finset L.VInf) (η : SpinConfig L.VInf) : PMF (Δ → Bool) :=
  PMF.ofFintype
    (fun τ ↦ ENNReal.ofReal
      (Real.exp (-L.dlrBoundaryHamiltonian Φ Δ η τ) /
        ∑ τ' : Δ → Bool, Real.exp (-L.dlrBoundaryHamiltonian Φ Δ η τ')))
    (by
      set Z : ℝ := ∑ τ' : Δ → Bool, Real.exp (-L.dlrBoundaryHamiltonian Φ Δ η τ')
      have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
      rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le,
        ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])

@[simp]
theorem dlrSpecPMF_apply (L : InfiniteLatticeTower) (Φ : Interaction L.VInf)
    (Δ : Finset L.VInf) (η : SpinConfig L.VInf) (τ : Δ → Bool) :
    L.dlrSpecPMF Φ Δ η τ =
      ENNReal.ofReal
        (Real.exp (-L.dlrBoundaryHamiltonian Φ Δ η τ) /
          ∑ τ' : Δ → Bool, Real.exp (-L.dlrBoundaryHamiltonian Φ Δ η τ')) := by
  simp [dlrSpecPMF]

/-- Shifting an absolutely summable symmetric interaction `Φ` by `Interaction.siteConst c` shifts
`dlrBoundaryHamiltonian` on `Δ` by the configuration-independent constant `|Δ| c`. -/
theorem dlrBoundaryHamiltonian_add_siteConst (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (c : ℝ) (Δ : Finset L.VInf) (η : SpinConfig L.VInf) (τ : Δ → Bool) :
    L.dlrBoundaryHamiltonian (Φ + Interaction.siteConst c) Δ η τ =
      L.dlrBoundaryHamiltonian Φ Δ η τ + (Δ.card : ℝ) * c := by
  classical
  have hsumΦ := L.summable_dlrBoundaryHamiltonian hΦ_sum hΦ_sym Δ η τ
  have hsumC := L.summable_dlrBoundaryHamiltonian
    (Interaction.isAbsSummable_siteConst c L.origin) (L.isSymmetricInteraction_siteConst c) Δ η τ
  rw [dlrBoundaryHamiltonian_def, dlrBoundaryHamiltonian_def]
  simp_rw [Interaction.add_potential]
  rw [hsumΦ.tsum_add hsumC]
  congr 1
  let sing : Δ → {Γ : Finset L.VInf // (Γ ∩ Δ).Nonempty} := fun x ↦
    ⟨{x.1}, by
      rw [Finset.singleton_inter_of_mem x.2]
      exact Finset.singleton_nonempty x.1⟩
  have hsing_inj : Injective sing := by
    intro x₁ x₂ h
    have heq : ({x₁.1} : Finset L.VInf) = {x₂.1} := congrArg Subtype.val h
    exact Subtype.ext (Finset.singleton_injective heq)
  have hsupp : ∀ Γ : {Γ : Finset L.VInf // (Γ ∩ Δ).Nonempty},
      Γ ∉ Finset.univ.image sing →
        (Interaction.siteConst c).potential Γ.1 (fun x ↦ spliceFinsetConfig Δ η τ x.1) = 0 := by
    intro Γ hΓ
    rw [Interaction.siteConst_potential]
    have hne : Γ.1.card ≠ 1 := by
      intro hcard
      apply hΓ
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨z, hz⟩ := Γ.2
      have hzΓ : z ∈ ({y} : Finset L.VInf) := hy ▸ (Finset.mem_inter.mp hz).1
      have hzy : z = y := Finset.mem_singleton.mp hzΓ
      have hyΔ : y ∈ Δ := hzy ▸ (Finset.mem_inter.mp hz).2
      refine Finset.mem_image.mpr ⟨⟨y, hyΔ⟩, Finset.mem_univ _, ?_⟩
      exact Subtype.ext hy.symm
    simp [hne]
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun x _ y _ h ↦ hsing_inj h)]
  have hval : ∀ x : Δ,
      (Interaction.siteConst c).potential (sing x).1
        (fun y ↦ spliceFinsetConfig Δ η τ y.1) = c := by
    intro x
    simp [sing]
  simp_rw [hval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Shifting `Φ` by `Interaction.siteConst c` leaves the finite-volume DLR specification
`dlrSpecPMF` unchanged. -/
theorem dlrSpecPMF_add_siteConst (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (c : ℝ) (Δ : Finset L.VInf) (η : SpinConfig L.VInf) :
    L.dlrSpecPMF (Φ + Interaction.siteConst c) Δ η = L.dlrSpecPMF Φ Δ η := by
  ext τ
  rw [dlrSpecPMF_apply, dlrSpecPMF_apply]
  congr 1
  simp_rw [L.dlrBoundaryHamiltonian_add_siteConst hΦ_sum hΦ_sym c Δ η]
  have hexp : ∀ τ' : Δ → Bool,
      Real.exp (-(L.dlrBoundaryHamiltonian Φ Δ η τ' + (Δ.card : ℝ) * c)) =
        Real.exp (-((Δ.card : ℝ) * c)) * Real.exp (-L.dlrBoundaryHamiltonian Φ Δ η τ') := by
    intro τ'
    rw [neg_add, Real.exp_add, mul_comm]
  simp_rw [hexp]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Dobrushin–Lanford–Ruelle (DLR) Gibbs measure consistency on the infinite-volume spin space
`SpinConfig L.VInf` with respect to an interaction `Φ`: `μ` is a probability measure invariant
under resampling every finite volume `Δ ⊂ V(Λ_∞)` according to `dlrSpecPMF Φ Δ`. -/
def IsDLRGibbsMeasure (L : InfiniteLatticeTower) (Φ : Interaction L.VInf)
    (μ : Measure (SpinConfig L.VInf)) : Prop :=
  IsProbabilityMeasure μ ∧
  ∀ (Δ : Finset L.VInf) (A : Set (SpinConfig L.VInf)), MeasurableSet A →
    μ A = ∫⁻ η, (∑ τ : Δ → Bool,
      (L.dlrSpecPMF Φ Δ η τ : ENNReal) *
        A.indicator (1 : SpinConfig L.VInf → ENNReal) (spliceFinsetConfig Δ η τ)) ∂μ

theorem isDLRGibbsMeasure_def (L : InfiniteLatticeTower) (Φ : Interaction L.VInf)
    (μ : Measure (SpinConfig L.VInf)) :
    L.IsDLRGibbsMeasure Φ μ =
      (IsProbabilityMeasure μ ∧
      ∀ (Δ : Finset L.VInf) (A : Set (SpinConfig L.VInf)), MeasurableSet A →
        μ A = ∫⁻ η, (∑ τ : Δ → Bool,
          (L.dlrSpecPMF Φ Δ η τ : ENNReal) *
            A.indicator (1 : SpinConfig L.VInf → ENNReal) (spliceFinsetConfig Δ η τ)) ∂μ) := by
  rfl

/-- Adding a single-site constant interaction `Interaction.siteConst c` preserves the set of
infinite-volume DLR Gibbs measures of `Φ`. -/
theorem isDLRGibbsMeasure_add_siteConst_iff (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (c : ℝ) (μ : Measure (SpinConfig L.VInf)) :
    L.IsDLRGibbsMeasure (Φ + Interaction.siteConst c) μ ↔ L.IsDLRGibbsMeasure Φ μ := by
  rw [isDLRGibbsMeasure_def, isDLRGibbsMeasure_def]
  simp_rw [L.dlrSpecPMF_add_siteConst hΦ_sum hΦ_sym c]

/-- Infinite-volume block-spin RGT relation `ν = T μ` between probability measures on
`SpinConfig L.VInf`, characterized by all finite-dimensional cylinder marginals
`ν({σ | σ|_Δ = τ}) = ∫ (∏_{x ∈ Δ} t(τ_x | s|_{B_x})) dμ(s)`. -/
def IsInfiniteBlockRGTImage (L : InfiniteLatticeTower)
    (μ ν : Measure (SpinConfig L.VInf)) : Prop :=
  IsProbabilityMeasure μ ∧
  IsProbabilityMeasure ν ∧
  ∀ (Δ : Finset L.VInf) (τ : Δ → Bool),
    ν {σ : SpinConfig L.VInf | ∀ x : Δ, σ x.1 = τ x} =
      ∫⁻ s, ENNReal.ofReal
        (∏ x : Δ, L.toCoveringRGTTower.rule.prob (τ x)
          (fun j ↦ s (L.infBlock (x.1, j)))) ∂μ

theorem isInfiniteBlockRGTImage_def (L : InfiniteLatticeTower)
    (μ ν : Measure (SpinConfig L.VInf)) :
    L.IsInfiniteBlockRGTImage μ ν =
      (IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      ∀ (Δ : Finset L.VInf) (τ : Δ → Bool),
        ν {σ : SpinConfig L.VInf | ∀ x : Δ, σ x.1 = τ x} =
          ∫⁻ s, ENNReal.ofReal
            (∏ x : Δ, L.toCoveringRGTTower.rule.prob (τ x)
              (fun j ↦ s (L.infBlock (x.1, j)))) ∂μ) := by rfl

/-- `Φ'` is a DLR renormalized interaction of `Φ` under the infinite-volume block-spin RGT `T`
if `Φ, Φ' ∈ ℬ¹` are `G_∞ × ℤ₂`-symmetric, at least one DLR Gibbs measure `μ` of `Φ` admits an
infinite-volume RGT image `ν = T μ`, and every RGT image `ν = T μ` of a DLR Gibbs measure `μ` of
`Φ` is a DLR Gibbs measure of `Φ'`. -/
@[expose] def IsDLRRenormalizedInteraction (L : InfiniteLatticeTower)
    (Φ Φ' : Interaction L.VInf) : Prop :=
  Φ.IsAbsSummable L.origin ∧
  L.IsSymmetricInteraction Φ ∧
  Φ'.IsAbsSummable L.origin ∧
  L.IsSymmetricInteraction Φ' ∧
  (∃ μ ν : Measure (SpinConfig L.VInf),
    L.IsDLRGibbsMeasure Φ μ ∧ L.IsInfiniteBlockRGTImage μ ν) ∧
  ∀ μ ν : Measure (SpinConfig L.VInf),
    L.IsDLRGibbsMeasure Φ μ → L.IsInfiniteBlockRGTImage μ ν → L.IsDLRGibbsMeasure Φ' ν

theorem isDLRRenormalizedInteraction_def (L : InfiniteLatticeTower)
    (Φ Φ' : Interaction L.VInf) :
    L.IsDLRRenormalizedInteraction Φ Φ' =
      (Φ.IsAbsSummable L.origin ∧
      L.IsSymmetricInteraction Φ ∧
      Φ'.IsAbsSummable L.origin ∧
      L.IsSymmetricInteraction Φ' ∧
      (∃ μ ν : Measure (SpinConfig L.VInf),
        L.IsDLRGibbsMeasure Φ μ ∧ L.IsInfiniteBlockRGTImage μ ν) ∧
      ∀ μ ν : Measure (SpinConfig L.VInf),
        L.IsDLRGibbsMeasure Φ μ → L.IsInfiniteBlockRGTImage μ ν →
          L.IsDLRGibbsMeasure Φ' ν) := by rfl

/-- Adding a single-site constant `Interaction.siteConst c` to a DLR renormalized interaction
`Φ₀` yields another DLR renormalized interaction of `Φ`. -/
theorem IsDLRRenormalizedInteraction.add_siteConst {L : InfiniteLatticeTower}
    {Φ Φ₀ : Interaction L.VInf} (hre : L.IsDLRRenormalizedInteraction Φ Φ₀) (c : ℝ) :
    L.IsDLRRenormalizedInteraction Φ (Φ₀ + Interaction.siteConst c) :=
  ⟨hre.1, hre.2.1,
   Φ₀.isAbsSummable_add hre.2.2.1 (Interaction.isAbsSummable_siteConst c L.origin),
   L.isSymmetricInteraction_add hre.2.2.2.1 (L.isSymmetricInteraction_siteConst c),
   hre.2.2.2.2.1,
   fun μ ν hμ hν ↦
     (L.isDLRGibbsMeasure_add_siteConst_iff hre.2.2.1 hre.2.2.2.1 c ν).mpr
       (hre.2.2.2.2.2 μ ν hμ hν)⟩

/-! ### Finite-Volume RGT Approximation Conjecture and Agreement with Inverse-Limit RGT -/

/-- Sub-extensive (`o(|Λ_n|)`) finite-volume RGT approximation between `Φ` and `Φ'`:
`R_{n+1} H_{n+1}^Φ = H_n^{Φ'} + δH_n` with `lim_{n → ∞} ‖δH_n‖_∞ / |Λ_n| = 0`. -/
def SatisfiesFiniteVolumeRGTApprox (L : InfiniteLatticeTower) {Φ Φ' : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (hΦ'_sum : Φ'.IsAbsSummable L.origin) (hΦ'_sym : L.IsSymmetricInteraction Φ') : Prop :=
  ∃ δH : ∀ n : ℕ, SpinConfig (L.toCoveringRGTTower.VAt n) → ℝ,
    (∀ n : ℕ,
      L.toCoveringRGTTower.levelRGT n ((L.interactionHamiltonian hΦ_sum hΦ_sym).level (n + 1)) =
        (L.interactionHamiltonian hΦ'_sum hΦ'_sym).level n + δH n) ∧
    Tendsto (fun n : ℕ ↦ configSupNorm (δH n) / (L.toCoveringRGTTower.vol n : ℝ)) atTop (𝓝 0)

theorem satisfiesFiniteVolumeRGTApprox_def (L : InfiniteLatticeTower) {Φ Φ' : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (hΦ'_sum : Φ'.IsAbsSummable L.origin) (hΦ'_sym : L.IsSymmetricInteraction Φ') :
    L.SatisfiesFiniteVolumeRGTApprox hΦ_sum hΦ_sym hΦ'_sum hΦ'_sym =
      (∃ δH : ∀ n : ℕ, SpinConfig (L.toCoveringRGTTower.VAt n) → ℝ,
        (∀ n : ℕ,
          L.toCoveringRGTTower.levelRGT n
              ((L.interactionHamiltonian hΦ_sum hΦ_sym).level (n + 1)) =
            (L.interactionHamiltonian hΦ'_sum hΦ'_sym).level n + δH n) ∧
        Tendsto (fun n : ℕ ↦ configSupNorm (δH n) / (L.toCoveringRGTTower.vol n : ℝ))
          atTop (𝓝 0)) := by rfl

@[simp]
theorem satisfiesFiniteVolumeRGTApprox_iff (L : InfiniteLatticeTower) {Φ Φ' : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (hΦ'_sum : Φ'.IsAbsSummable L.origin) (hΦ'_sym : L.IsSymmetricInteraction Φ') :
    L.SatisfiesFiniteVolumeRGTApprox hΦ_sum hΦ_sym hΦ'_sum hΦ'_sym ↔
      ∃ δH : ∀ n : ℕ, SpinConfig (L.toCoveringRGTTower.VAt n) → ℝ,
        (∀ n : ℕ,
          L.toCoveringRGTTower.levelRGT n
              ((L.interactionHamiltonian hΦ_sum hΦ_sym).level (n + 1)) =
            (L.interactionHamiltonian hΦ'_sum hΦ'_sym).level n + δH n) ∧
        Tendsto (fun n : ℕ ↦ configSupNorm (δH n) / (L.toCoveringRGTTower.vol n : ℝ))
          atTop (𝓝 0) := by rfl

/-- Unconditional infinite-temperature verification of `SatisfiesFiniteVolumeRGTApprox`: the zero
interaction `Φ = 0` renormalizes at every finite level with zero error (`δH_n = 0`) to the exact
single-site entropy constant `Φ' = siteConst (-((b - 1) log 2))`. -/
theorem satisfiesFiniteVolumeRGTApprox_zero (L : InfiniteLatticeTower) :
    let c₀ : ℝ := -(((L.toCoveringRGTTower.b : ℝ) - 1) * Real.log 2)
    L.SatisfiesFiniteVolumeRGTApprox
      (Interaction.isAbsSummable_zero L.origin)
      L.isSymmetricInteraction_zero
      (Interaction.isAbsSummable_siteConst c₀ L.origin)
      (L.isSymmetricInteraction_siteConst c₀) := by
  intro c₀
  rw [satisfiesFiniteVolumeRGTApprox_def]
  refine ⟨fun _ ↦ 0, fun n ↦ ?_, ?_⟩
  · ext σ
    change L.toCoveringRGTTower.levelRGT n
        ((L.interactionHamiltonian (Interaction.isAbsSummable_zero L.origin)
          L.isSymmetricInteraction_zero).level (n + 1)) σ =
      (L.interactionHamiltonian (Interaction.isAbsSummable_siteConst c₀ L.origin)
        (L.isSymmetricInteraction_siteConst c₀)).level n σ + 0
    rw [add_zero, L.interactionHamiltonian_zero, CoveringRGTTower.InverseLimitSpace.zero_level,
      CoveringRGTTower.levelRGT_apply, finiteRGT_apply, L.interactionHamiltonian_siteConst,
      CoveringRGTTower.constDensity_level]
    have h0s : ∀ s : SpinConfig (L.toCoveringRGTTower.VAt (n + 1)),
        (0 : SpinConfig (L.toCoveringRGTTower.VAt (n + 1)) → ℝ) s = 0 := fun _ ↦ rfl
    have hsum : (∑ s : SpinConfig (L.toCoveringRGTTower.VAt (n + 1)),
        finiteVolumeKernel L.toCoveringRGTTower.rule (L.toCoveringRGTTower.block n) σ s *
          Real.exp (-(0 : SpinConfig (L.toCoveringRGTTower.VAt (n + 1)) → ℝ) s)) =
        (2 : ℝ) ^ (L.toCoveringRGTTower.vol (n + 1) - L.toCoveringRGTTower.vol n) := by
      simp only [h0s, neg_zero, Real.exp_zero, mul_one]
      exact L.toCoveringRGTTower.lemma_3_3 n σ
    have hvol_sub : L.toCoveringRGTTower.vol (n + 1) - L.toCoveringRGTTower.vol n =
        (L.toCoveringRGTTower.b - 1) * L.toCoveringRGTTower.vol n := by
      rw [L.toCoveringRGTTower.vol_succ n, Nat.sub_one_mul]
    rw [hsum, hvol_sub, Real.log_pow, Nat.cast_mul,
      Nat.cast_sub L.toCoveringRGTTower.one_lt_b.le, Nat.cast_one]
    dsimp only [c₀]
    ring
  · have hzero : (fun n : ℕ ↦
        configSupNorm (0 : SpinConfig (L.toCoveringRGTTower.VAt n) → ℝ) /
          (L.toCoveringRGTTower.vol n : ℝ)) = fun _ ↦ 0 := by
      ext n
      rw [configSupNorm_zero, zero_div]
    rw [hzero]
    exact tendsto_const_nhds

/-- Open finite-volume RGT approximation conjecture (`arXiv:2609.18356v1`):
whenever an absolutely summable symmetric interaction `Φ` with `H^Φ ∈ 𝒱_phys` admits a DLR
renormalized interaction `Φ₀` under the infinite-volume block-spin RGT `T`, there exists a
single-site constant shift `c ∈ ℝ` (`Φ' = Φ₀ + siteConst c`) satisfying
`SatisfiesFiniteVolumeRGTApprox`. -/
def ArzConjecture1 (L : InfiniteLatticeTower) : Prop :=
  ∀ (Φ Φ₀ : Interaction L.VInf)
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ),
    L.interactionHamiltonian hΦ_sum hΦ_sym ∈ L.toCoveringRGTTower.PhysicalSubspace →
    ∀ (hre : L.IsDLRRenormalizedInteraction Φ Φ₀),
      ∃ c : ℝ,
        L.SatisfiesFiniteVolumeRGTApprox hΦ_sum hΦ_sym
          (Φ₀.isAbsSummable_add hre.2.2.1 (Interaction.isAbsSummable_siteConst c L.origin))
          (L.isSymmetricInteraction_add hre.2.2.2.1 (L.isSymmetricInteraction_siteConst c))

theorem arzConjecture1_def (L : InfiniteLatticeTower) :
    L.ArzConjecture1 =
      (∀ (Φ Φ₀ : Interaction L.VInf)
        (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ),
        L.interactionHamiltonian hΦ_sum hΦ_sym ∈ L.toCoveringRGTTower.PhysicalSubspace →
        ∀ (hre : L.IsDLRRenormalizedInteraction Φ Φ₀),
          ∃ c : ℝ,
            L.SatisfiesFiniteVolumeRGTApprox hΦ_sum hΦ_sym
              (Φ₀.isAbsSummable_add hre.2.2.1 (Interaction.isAbsSummable_siteConst c L.origin))
              (L.isSymmetricInteraction_add hre.2.2.2.1
                (L.isSymmetricInteraction_siteConst c))) := by rfl

@[simp]
theorem arzConjecture1_iff (L : InfiniteLatticeTower) :
    L.ArzConjecture1 ↔
      ∀ (Φ Φ₀ : Interaction L.VInf)
        (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ),
        L.interactionHamiltonian hΦ_sum hΦ_sym ∈ L.toCoveringRGTTower.PhysicalSubspace →
        ∀ (hre : L.IsDLRRenormalizedInteraction Φ Φ₀),
          ∃ c : ℝ,
            L.SatisfiesFiniteVolumeRGTApprox hΦ_sum hΦ_sym
              (Φ₀.isAbsSummable_add hre.2.2.1 (Interaction.isAbsSummable_siteConst c L.origin))
              (L.isSymmetricInteraction_add hre.2.2.2.1
                (L.isSymmetricInteraction_siteConst c)) := by rfl

/-- If `H^Φ ∈ 𝒱_phys` and `(Φ, Φ')` satisfies `SatisfiesFiniteVolumeRGTApprox`, then the
inverse-limit RGT evaluates to `(R H^Φ).1 = H^{Φ'}` and `H^{Φ'}` automatically belongs to
`𝒱_phys`. -/
theorem corollary_2_10_of_approx (L : InfiniteLatticeTower) {Φ Φ' : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (hΦ'_sum : Φ'.IsAbsSummable L.origin) (hΦ'_sym : L.IsSymmetricInteraction Φ')
    (hΦ_phys : L.interactionHamiltonian hΦ_sum hΦ_sym ∈ L.toCoveringRGTTower.PhysicalSubspace)
    (happrox : L.SatisfiesFiniteVolumeRGTApprox hΦ_sum hΦ_sym hΦ'_sum hΦ'_sym) :
    (L.toCoveringRGTTower.limitRGT ⟨L.interactionHamiltonian hΦ_sum hΦ_sym, hΦ_phys⟩).1 =
      L.interactionHamiltonian hΦ'_sum hΦ'_sym ∧
    L.interactionHamiltonian hΦ'_sum hΦ'_sym ∈ L.toCoveringRGTTower.PhysicalSubspace := by
  let T := L.toCoveringRGTTower
  let HΦ := L.interactionHamiltonian hΦ_sum hΦ_sym
  let HΦ' := L.interactionHamiltonian hΦ'_sum hΦ'_sym
  rw [satisfiesFiniteVolumeRGTApprox_def] at happrox
  obtain ⟨δH, hδH_eq, hδH_tend⟩ := happrox
  have heq : (T.limitRGT ⟨HΦ, hΦ_phys⟩).1 = HΦ' := by
    ext m σ
    have ht_lim := T.tendsto_rgtApproxSeq_limitRGT ⟨HΦ, hΦ_phys⟩ m
    have hseq_eq : T.rgtApproxSeq HΦ m = fun d : ℕ ↦
        HΦ'.level m + T.normProj (Nat.le_add_right m d) (δH (m + d)) := by
      ext d τ
      rw [CoveringRGTTower.rgtApproxSeq_def, hδH_eq (m + d), T.normProj_add,
        HΦ'.proj_compat (Nat.le_add_right m d)]
    have ht_err : Tendsto
        (fun d : ℕ ↦ T.normProj (Nat.le_add_right m d) (δH (m + d))) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hshift : Tendsto
          (fun d : ℕ ↦ configSupNorm (δH (m + d)) / (T.vol (m + d) : ℝ)) atTop (𝓝 0) := by
        have h1 := (tendsto_add_atTop_iff_nat m).mpr hδH_tend
        exact h1.congr fun d ↦ by rw [add_comm]
      have hupper_tend : Tendsto
          (fun d : ℕ ↦ (T.vol m : ℝ) * (configSupNorm (δH (m + d)) / (T.vol (m + d) : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hshift
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hupper_tend
      rw [← configSupNorm_eq_norm]
      have hproj := T.configSupNorm_normProj_le (Nat.le_add_right m d) (δH (m + d))
      rw [Nat.add_sub_cancel_left] at hproj
      refine hproj.trans_eq ?_
      have hvol_md : (T.vol (m + d) : ℝ) = (T.b : ℝ) ^ d * (T.vol m : ℝ) := by
        rw [T.vol_cast_eq_pow_mul (m + d), T.vol_cast_eq_pow_mul m, pow_add]
        ring
      rw [hvol_md, div_eq_mul_inv, mul_inv]
      calc ((T.b : ℝ) ^ d)⁻¹ * configSupNorm (δH (m + d))
          = (((T.vol m : ℝ) * (T.vol m : ℝ)⁻¹) * ((T.b : ℝ) ^ d)⁻¹) *
              configSupNorm (δH (m + d)) := by
            rw [mul_inv_cancel₀ (T.vol_cast_ne_zero m), one_mul]
        _ = (T.vol m : ℝ) *
              (configSupNorm (δH (m + d)) * (((T.b : ℝ) ^ d)⁻¹ * (T.vol m : ℝ)⁻¹)) := by
            ring
    have ht_rhs : Tendsto (T.rgtApproxSeq HΦ m) atTop (𝓝 (HΦ'.level m)) := by
      rw [hseq_eq]
      simpa only [add_zero] using tendsto_const_nhds.add ht_err
    exact congrFun (tendsto_nhds_unique ht_lim ht_rhs) σ
  exact ⟨heq, by
    change HΦ' ∈ T.PhysicalSubspace
    rw [← heq]
    exact (T.limitRGT ⟨HΦ, hΦ_phys⟩).2⟩

/-- Conditional consequence of `ArzConjecture1`: for every `Φ ∈ ℬ¹` with `H^Φ ∈ 𝒱_phys` admitting
a DLR renormalized interaction `Φ₀ ∈ ℬ¹`, there exists a single-site constant shift `c ∈ ℝ` such
that `Φ' = Φ₀ + siteConst c` is a DLR renormalized interaction of `Φ`, `H^{Φ'} ∈ 𝒱_phys` with
`R H^Φ = H^{Φ'}` in `𝒱_phys`, and `H^{Φ₀} ∈ 𝒱_phys` with `R [H^Φ] = [H^{Φ₀}]` in the quotient
space `𝒱̂ = 𝒱_phys / ℝ`. -/
theorem corollary_2_10 (L : InfiniteLatticeTower) {Φ Φ₀ : Interaction L.VInf}
    (hconj : L.ArzConjecture1)
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (hΦ_phys : L.interactionHamiltonian hΦ_sum hΦ_sym ∈ L.toCoveringRGTTower.PhysicalSubspace)
    (hre : L.IsDLRRenormalizedInteraction Φ Φ₀) :
    ∃ c : ℝ,
      let Φ' : Interaction L.VInf := Φ₀ + Interaction.siteConst c
      let hΦ'_sum : Φ'.IsAbsSummable L.origin :=
        Φ₀.isAbsSummable_add hre.2.2.1 (Interaction.isAbsSummable_siteConst c L.origin)
      let hΦ'_sym : L.IsSymmetricInteraction Φ' :=
        L.isSymmetricInteraction_add hre.2.2.2.1 (L.isSymmetricInteraction_siteConst c)
      L.IsDLRRenormalizedInteraction Φ Φ' ∧
      (∃ hΦ'_phys :
          L.interactionHamiltonian hΦ'_sum hΦ'_sym ∈ L.toCoveringRGTTower.PhysicalSubspace,
        L.toCoveringRGTTower.limitRGT ⟨L.interactionHamiltonian hΦ_sum hΦ_sym, hΦ_phys⟩ =
          ⟨L.interactionHamiltonian hΦ'_sum hΦ'_sym, hΦ'_phys⟩) ∧
      (∃ hΦ₀_phys :
          L.interactionHamiltonian hre.2.2.1 hre.2.2.2.1 ∈ L.toCoveringRGTTower.PhysicalSubspace,
        L.toCoveringRGTTower.quotientLimitRGT
            (Submodule.Quotient.mk ⟨L.interactionHamiltonian hΦ_sum hΦ_sym, hΦ_phys⟩) =
          Submodule.Quotient.mk ⟨L.interactionHamiltonian hre.2.2.1 hre.2.2.2.1, hΦ₀_phys⟩) := by
  obtain ⟨c, happrox⟩ := hconj Φ Φ₀ hΦ_sum hΦ_sym hΦ_phys hre
  refine ⟨c, ?_⟩
  dsimp only
  set hΦ'_sum := Φ₀.isAbsSummable_add hre.2.2.1 (Interaction.isAbsSummable_siteConst c L.origin)
  set hΦ'_sym := L.isSymmetricInteraction_add hre.2.2.2.1 (L.isSymmetricInteraction_siteConst c)
  obtain ⟨heq_val, hΦ'_phys⟩ :=
    L.corollary_2_10_of_approx hΦ_sum hΦ_sym hΦ'_sum hΦ'_sym hΦ_phys happrox
  have hH_decomp : L.interactionHamiltonian hΦ'_sum hΦ'_sym =
      L.interactionHamiltonian hre.2.2.1 hre.2.2.2.1 +
        L.toCoveringRGTTower.constDensity c := by
    rw [L.interactionHamiltonian_add hre.2.2.1 hre.2.2.2.1
      (Interaction.isAbsSummable_siteConst c L.origin) (L.isSymmetricInteraction_siteConst c),
      L.interactionHamiltonian_siteConst c]
  have hH₀_eq : L.interactionHamiltonian hre.2.2.1 hre.2.2.2.1 =
      L.interactionHamiltonian hΦ'_sum hΦ'_sym - L.toCoveringRGTTower.constDensity c := by
    rw [hH_decomp, add_sub_cancel_right]
  have hΦ₀_phys :
      L.interactionHamiltonian hre.2.2.1 hre.2.2.2.1 ∈ L.toCoveringRGTTower.PhysicalSubspace := by
    rw [hH₀_eq]
    exact L.toCoveringRGTTower.PhysicalSubspace.sub_mem hΦ'_phys
      (L.toCoveringRGTTower.constDensity_mem_physicalSubspace c)
  have hlim_eq :
      L.toCoveringRGTTower.limitRGT ⟨L.interactionHamiltonian hΦ_sum hΦ_sym, hΦ_phys⟩ =
        ⟨L.interactionHamiltonian hΦ'_sum hΦ'_sym, hΦ'_phys⟩ :=
    Subtype.ext heq_val
  refine ⟨hre.add_siteConst c, ⟨hΦ'_phys, hlim_eq⟩, ⟨hΦ₀_phys, ?_⟩⟩
  rw [CoveringRGTTower.quotientLimitRGT_mk, hlim_eq, Submodule.Quotient.eq,
    CoveringRGTTower.mem_constEnergySubmodule_iff]
  refine ⟨c, Subtype.ext ?_⟩
  change L.toCoveringRGTTower.constDensity c =
    L.interactionHamiltonian hΦ'_sum hΦ'_sym - L.interactionHamiltonian hre.2.2.1 hre.2.2.2.1
  rw [hH_decomp, add_sub_cancel_left]

end InfiniteLatticeTower

end Papers.arxiv_2609_18356
