module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import Papers.arxiv_2607_07180.SemialgebraicHomeomorph
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.CAD.Partition
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected

import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Cylindrical Algebraic Decomposition in `Fin.snoc` Coordinates

Formalization of `L`-invariance, properties of Collins' projection `PROJ(L)`,
coordinate-reversed (`Fin.snoc`) cylindrical algebraic decompositions, and Theorem 3.1 (`thm:cad`)
including semialgebraic cube homeomorphisms (`arXiv:2607.07180`, Section 3).

## Main declarations

- **`L`-invariance & `PROJ`**: `IsPolySignInvariant`, `projPoly`, `projPoly_mono`,
  `finite_and_isSemialgebraic_connectedComponentIn`, `projPoly_signConditions_spec`,
  `iteratedProjPolyAt`.
- **`Fin.snoc` CAD & Theorem 3.1**: `IsSnocCAD`, `IsSnocCAD.*`,
  `exists_snocCAD_signInvariant`, `IsSnocCAD.exists_isSemialgebraicHomeomorph_openCube`,
  `cad_theorem`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 3,
lines 291--371): `L`-invariance, `PROJ(L)` properties (items 1--3), and Theorem 3.1. Source
discrepancies: none.
-/

@[expose] public section

open Function MvPolynomial Set Topology
open scoped Polynomial

namespace Papers.arxiv_2607_07180

/-! ### Section 1: `L`-Invariance and `PROJ(L)` Properties -/

section Projection

/-- A set `C ⊆ ℝ^n` is **`L`-invariant** if every polynomial `f ∈ L` has constant sign on `C`. -/
def IsPolySignInvariant {n : ℕ} (L : Finset (MvPolynomial (Fin n) ℝ)) (C : Set (Fin n → ℝ)) :
    Prop :=
  ∀ f ∈ L, TauCeti.SignInvariant (fun x ↦ eval x f) C

theorem isPolySignInvariant_def {n : ℕ} (L : Finset (MvPolynomial (Fin n) ℝ))
    (C : Set (Fin n → ℝ)) :
    IsPolySignInvariant L C = ∀ f ∈ L, TauCeti.SignInvariant (fun x ↦ eval x f) C := rfl

/-- Sign invariance is monotone under shrinking the polynomial family `L`. -/
theorem IsPolySignInvariant.mono {n : ℕ} {L₁ L₂ : Finset (MvPolynomial (Fin n) ℝ)}
    {C : Set (Fin n → ℝ)} (h : L₁ ⊆ L₂) (h₂ : IsPolySignInvariant L₂ C) :
    IsPolySignInvariant L₁ C := fun f hf ↦ h₂ f (h hf)

/-- The projection operator `PROJ(L) ⊆ ℝ[X_1, …, X_n]` for `L ⊆ ℝ[X_1, …, X_{n+1}]`,
eliminating the last variable `X_{n+1}` (`Fin.last n`) via Collins' projection. -/
noncomputable def projPoly (n : ℕ) (L : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    Finset (MvPolynomial (Fin n) ℝ) :=
  by classical exact
    ((L.image revPoly).image (MvPolynomial.finSuccEquiv ℝ n)).collinsProjection.image revPoly

/-- `PROJ` is monotone: `L₁ ⊆ L₂ → PROJ(L₁) ⊆ PROJ(L₂)`. -/
theorem projPoly_mono (n : ℕ) {L₁ L₂ : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    (h : L₁ ⊆ L₂) : projPoly n L₁ ⊆ projPoly n L₂ := by
  classical
  exact Finset.image_subset_image (Finset.collinsProjection_mono
    (Finset.image_subset_image (Finset.image_subset_image h)))

/-- Every connected component of a semialgebraic subset of `Fin n → ℝ` is semialgebraic, and
the set of connected components is finite. -/
theorem finite_and_isSemialgebraic_connectedComponentIn {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    (connectedComponentIn S '' S).Finite ∧
      ∀ C ∈ connectedComponentIn S '' S, IsConnected C ∧ TauCeti.IsSemialgebraic C := by
  classical
  obtain ⟨𝒞, h𝒞fin, _, h𝒞prop, h𝒞eq⟩ := hS.exists_finite_isConnected_partition
  have hmem_fin : ∀ x ∈ S, connectedComponentIn S x ∈
      (fun ℱ : Finset (Set (Fin n → ℝ)) ↦ ⋃₀ (ℱ : Set (Set (Fin n → ℝ)))) ''
        (h𝒞fin.toFinset.powerset : Set (Finset (Set (Fin n → ℝ)))) := by
    intro x hxS
    let ℱ : Finset (Set (Fin n → ℝ)) :=
      h𝒞fin.toFinset.filter fun E ↦ E ⊆ connectedComponentIn S x
    refine ⟨ℱ, Finset.mem_powerset.mpr (Finset.filter_subset _ _), Set.ext fun y ↦ ?_⟩
    simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_filter, h𝒞fin.mem_toFinset, ℱ]
    constructor
    · rintro ⟨E, ⟨_, hE⟩, hyE⟩
      exact hE hyE
    · intro hy
      have hyS : y ∈ S := connectedComponentIn_subset S x hy
      have hyU : y ∈ ⋃₀ 𝒞 := by rw [h𝒞eq]; exact hyS
      obtain ⟨E, hE𝒞, hyE⟩ := Set.mem_sUnion.mp hyU
      have hEsub : E ⊆ S := h𝒞eq ▸ Set.subset_sUnion_of_mem hE𝒞
      have hEconn : IsConnected E := (h𝒞prop E hE𝒞).1
      have hE_cc : E ⊆ connectedComponentIn S x := by
        rw [connectedComponentIn_eq hy]
        exact hEconn.isPreconnected.subset_connectedComponentIn hyE hEsub
      exact ⟨E, ⟨hE𝒞, hE_cc⟩, hyE⟩
  refine ⟨(Set.Finite.image (fun ℱ : Finset (Set (Fin n → ℝ)) ↦
      ⋃₀ (ℱ : Set (Set (Fin n → ℝ)))) h𝒞fin.toFinset.powerset.finite_toSet).subset ?_, ?_⟩
  · rintro _ ⟨x, hxS, rfl⟩; exact hmem_fin x hxS
  · rintro _ ⟨x, hxS, rfl⟩
    refine ⟨⟨⟨x, mem_connectedComponentIn hxS⟩, isPreconnected_connectedComponentIn⟩, ?_⟩
    obtain ⟨ℱ, hℱpow, hℱ⟩ := hmem_fin x hxS
    rw [← hℱ]; dsimp only; rw [Set.sUnion_eq_biUnion]
    exact TauCeti.IsSemialgebraic.biUnion (Finset.finite_toSet ℱ) fun E hE ↦
      (h𝒞prop E (h𝒞fin.mem_toFinset.mp (Finset.mem_powerset.mp hℱpow hE))).2

private lemma isSemialgebraic_eval_snoc_root {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : TauCeti.IsSemialgebraic C) (ξ : ↥C → ℝ)
    (hsec : TauCeti.IsSemialgebraic (TauCeti.cylinder (revCoord n '' C) ''
      TauCeti.sectionSet (fun (_ : Fin 1) (x : ↥(revCoord n '' C)) ↦
        ξ ⟨revCoord n x.1, by
          obtain ⟨u, hu, hu'⟩ := x.2
          rwa [← hu', revCoord_involutive]⟩) 0)) :
    TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦
      @dite _ (x ∈ C) (Classical.propDecidable _) (fun hx ↦ ξ ⟨x, hx⟩) (fun _ ↦ 0)) C := by
  classical
  refine TauCeti.isSemialgebraicOn_def.mpr ⟨hC, ?_⟩
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun j ↦ j.castSucc) (fun _ ↦ Fin.last n)
      invFun := fun i ↦ Fin.lastCases (Sum.inr ()) Sum.inl i
      left_inv := fun z ↦ by cases z with | inl j => simp | inr u => cases u; simp
      right_inv := fun i ↦ by cases i using Fin.lastCases <;> simp }
  have himg : (fun z : Fin n ⊕ Unit → ℝ ↦ z ∘ e.symm) ⁻¹'
      (revCoord (n + 1) '' (TauCeti.cylinder (revCoord n '' C) ''
        TauCeti.sectionSet (fun (_ : Fin 1) (x : ↥(revCoord n '' C)) ↦
          ξ ⟨revCoord n x.1, by
            obtain ⟨u, hu, hu'⟩ := x.2
            rwa [← hu', revCoord_involutive]⟩) 0)) =
      Equiv.sumArrowEquivProdArrow (Fin n) Unit ℝ ⁻¹'
        C.graphOn (fun x (_ : Unit) ↦ if hx : x ∈ C then ξ ⟨x, hx⟩ else 0) := by
    ext z
    rw [Set.mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [Set.mem_image]
    have hcomp_eq : (z ∘ e.symm) = Fin.snoc (z ∘ Sum.inl) (z (Sum.inr ())) := by
      ext i; cases i using Fin.lastCases with
      | cast j => simp [e, Function.comp_def]
      | last => simp [e, Function.comp_def]
    rw [hcomp_eq]
    constructor
    · rintro ⟨w, ⟨⟨x, hxsec, rfl⟩, hwrev⟩⟩
      have hwsnoc : revCoord (n + 1) (TauCeti.cylinder (revCoord n '' C) x) =
          Fin.snoc (revCoord n x.1.1) x.2 := by
        ext i; cases i using Fin.lastCases with
        | cast j => simp [TauCeti.cylinder_def, Fin.rev_castSucc]
        | last => simp [TauCeti.cylinder_def]
      rw [hwsnoc] at hwrev
      have hinit : revCoord n x.1.1 = z ∘ Sum.inl := by
        simpa using congrArg Fin.init hwrev
      have hlast : x.2 = z (Sum.inr ()) := by
        simpa using congrFun hwrev (Fin.last n)
      have hzC : z ∘ Sum.inl ∈ C := by
        obtain ⟨u, huC, hu⟩ := x.1.2
        rw [← hinit, ← hu, revCoord_involutive]; exact huC
      refine ⟨hzC, ?_⟩
      simp only [hzC, ↓reduceDIte, ← hlast]
      rw [TauCeti.mem_sectionSet] at hxsec
      rw [← hxsec]
      congr 1; apply Subtype.ext; exact hinit.symm
    · rintro ⟨hzC, hzξ⟩
      let x₀ : ↥(revCoord n '' C) × ℝ :=
        (⟨revCoord n (z ∘ Sum.inl), Set.mem_image_of_mem _ hzC⟩, z (Sum.inr ()))
      refine ⟨TauCeti.cylinder (revCoord n '' C) x₀, ⟨x₀, ?_, rfl⟩, ?_⟩
      · rw [TauCeti.mem_sectionSet]
        have hpt : (⟨revCoord n x₀.1.1, by
            obtain ⟨u, hu, hu'⟩ := x₀.1.2
            rwa [← hu', revCoord_involutive]⟩ : ↥C) = ⟨z ∘ Sum.inl, hzC⟩ :=
          Subtype.ext (revCoord_involutive _)
        rw [hpt]; exact (by simpa [hzC] using hzξ : ξ ⟨z ∘ Sum.inl, hzC⟩ = z (Sum.inr ()))
      · ext i; cases i using Fin.lastCases with
        | cast j => simp [TauCeti.cylinder_def, x₀, Fin.rev_castSucc]
        | last => simp [TauCeti.cylinder_def, x₀]
  rw [← himg]
  exact (isSemialgebraic_image_revCoord.mpr hsec).preimage_comp e.symm

/-- The sign conditions determined by `projPoly n L` partition `Fin n → ℝ` into finitely many
semialgebraic sets. Over every connected component `C` of a sign-condition set, there exist
continuous semialgebraic functions `ξ_0 < ⋯ < ξ_{r-1} : C → ℝ` enumerating the real roots in
the last variable of the non-identically-zero specializations of `L` at each `x ∈ C`, and the
graph and band cells `snocStackCells C ξ` partition `{y | Fin.init y ∈ C}` into `L`-invariant
cells. -/
theorem projPoly_signConditions_spec (n : ℕ) (L : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    let P := projPoly n L
    let signSets := Set.range fun ε : P → SignType ↦
      {x : Fin n → ℝ | ∀ q : P, SignType.sign (eval x q.1) = ε q}
    (signSets.Finite ∧ Set.PairwiseDisjoint signSets id ∧ ⋃₀ signSets = Set.univ ∧
      ∀ S ∈ signSets, TauCeti.IsSemialgebraic S) ∧
    (∀ S ∈ signSets, ∀ C ∈ connectedComponentIn S '' S,
      IsConnected C ∧ TauCeti.IsSemialgebraic C ∧
      ∃ (r : ℕ) (ξ : Fin r → (Fin n → ℝ) → ℝ),
        (∀ i, ContinuousOn (ξ i) C) ∧
        (∀ i, TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ i x) C) ∧
        (∀ x ∈ C, StrictMono fun i ↦ ξ i x) ∧
        (∀ x ∈ C, Set.range (fun i ↦ ξ i x) = {t : ℝ | ∃ f ∈ L,
          (MvPolynomial.finSuccEquiv ℝ n (revPoly f)).map (MvPolynomial.eval (revCoord n x)) ≠ 0 ∧
          eval (Fin.snoc x t) f = 0}) ∧
        (∀ E ∈ snocStackCells C ξ, IsPolySignInvariant L E) ∧
        (snocStackCells C ξ).PairwiseDisjoint id ∧
        ⋃₀ snocStackCells C ξ = {y : Fin (n + 1) → ℝ | Fin.init y ∈ C}) := by
  classical
  intro P signSets
  have hsign_part : signSets.Finite ∧ Set.PairwiseDisjoint signSets id ∧ ⋃₀ signSets = Set.univ ∧
      ∀ S ∈ signSets, TauCeti.IsSemialgebraic S := by
    refine ⟨Set.finite_range _, ?_, ?_, ?_⟩
    · rintro A ⟨ε₁, rfl⟩ B ⟨ε₂, rfl⟩ hne
      rw [onFun, id, Set.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      congr 1; funext q; exact (hx₁ q).symm.trans (hx₂ q)
    · rw [Set.sUnion_range, Set.eq_univ_iff_forall]
      intro x
      exact Set.mem_iUnion.mpr ⟨fun q ↦ SignType.sign (eval x q.1), fun _ ↦ rfl⟩
    · rintro _ ⟨ε, rfl⟩
      convert TauCeti.IsSemialgebraic.iInter fun q : P ↦
        TauCeti.isSemialgebraic_sign_eval_eq q.1 (ε q) using 1
      ext x; simp
  refine ⟨hsign_part, ?_⟩
  rintro _ ⟨ε, rfl⟩ C ⟨x₀, hx₀, rfl⟩
  let S₀ : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ q : P, SignType.sign (eval x q.1) = ε q}
  have hS_sa : TauCeti.IsSemialgebraic S₀ := hsign_part.2.2.2 _ ⟨ε, rfl⟩
  have hC_conn : IsConnected (connectedComponentIn S₀ x₀) :=
    ⟨⟨x₀, mem_connectedComponentIn hx₀⟩, isPreconnected_connectedComponentIn⟩
  have hC_sa : TauCeti.IsSemialgebraic (connectedComponentIn S₀ x₀) :=
    (finite_and_isSemialgebraic_connectedComponentIn hS_sa).2 _ ⟨x₀, hx₀, rfl⟩ |>.2
  let C' := revCoord n '' connectedComponentIn S₀ x₀
  have hC'_pre : IsPreconnected C' :=
    hC_conn.isPreconnected.image (revCoord n) (revCoord n).continuous.continuousOn
  have hC'_sa : TauCeti.IsSemialgebraic C' := isSemialgebraic_image_revCoord.mpr hC_sa
  let F := (L.image revPoly).image (MvPolynomial.finSuccEquiv ℝ n)
  have hproj_sign : ∀ q ∈ F.collinsProjection,
      TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval₂ (RingHom.id ℝ) x q) C' := by
    intro q hq
    have hqP : revPoly q ∈ P := Finset.mem_image_of_mem _ hq
    refine TauCeti.signInvariant_def.mpr fun x hx y hy ↦ ?_
    obtain ⟨ux, hux, rfl⟩ := hx
    obtain ⟨uy, huy, rfl⟩ := hy
    have huxS := connectedComponentIn_subset S₀ x₀ hux
    have huyS := connectedComponentIn_subset S₀ x₀ huy
    simp only [MvPolynomial.eval₂_id, ← eval_revPoly]
    exact (huxS ⟨revPoly q, hqP⟩).trans (huyS ⟨revPoly q, hqP⟩).symm
  obtain ⟨D⟩ := TauCeti.nonempty_delineation_of_signInvariant_collinsProjection hC'_pre hproj_sign
  have hD_stack := D.isSemialgebraicStack hC'_sa
  let ξ : Fin D.count → (Fin n → ℝ) → ℝ := fun i x ↦
    if hx : revCoord n x ∈ C' then D.root i ⟨revCoord n x, hx⟩ else 0
  have h_stack_eq : ∀ E ∈ snocStackCells (connectedComponentIn S₀ x₀) ξ,
      ∃ E' ∈ TauCeti.stackCells C' D.root, revCoord (n + 1) '' E = E' := by
    intro E hE
    rcases mem_snocStackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨TauCeti.cylinder C' '' TauCeti.sectionSet D.root i,
        TauCeti.image_cylinder_sectionSet_mem_stackCells i, ?_⟩
      ext w
      constructor
      · rintro ⟨z, ⟨hzC, hz⟩, rfl⟩
        have hzC' : Fin.tail (revCoord (n + 1) z) ∈ C' := by
          rw [tail_revCoord]; exact Set.mem_image_of_mem _ hzC
        refine ⟨(⟨Fin.tail (revCoord (n + 1) z), hzC'⟩, revCoord (n + 1) z 0), ?_, ?_⟩
        · rw [TauCeti.mem_sectionSet]
          have hpt : (⟨revCoord n (Fin.init z), Set.mem_image_of_mem _ hzC⟩ : ↥C') =
              ⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ :=
            Subtype.ext (tail_revCoord z).symm
          change D.root i ⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ = revCoord (n + 1) z 0
          rw [← hpt]
          have h0 : revCoord (n + 1) z 0 = z (Fin.last n) := by simp
          rw [h0, hz]
          have hx' : revCoord n (Fin.init z) ∈ C' := Set.mem_image_of_mem _ hzC
          simp only [ξ, hx', ↓reduceDIte]
        · ext l; cases l using Fin.cases with
          | zero => simp
          | succ m =>
            rw [TauCeti.cylinder_apply_succ]
            rfl
      · rintro ⟨⟨p, ht⟩, hpsec, rfl⟩
        have hp' : Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht))) ∈
            connectedComponentIn S₀ x₀ := by
          rw [init_revCoord, TauCeti.tail_cylinder]
          obtain ⟨u, huC, hu⟩ := p.2
          rwa [← hu, revCoord_involutive]
        refine ⟨revCoord (n + 1) (TauCeti.cylinder C' (p, ht)), ⟨hp', ?_⟩, revCoord_involutive _⟩
        rw [TauCeti.mem_sectionSet] at hpsec
        have hlast : revCoord (n + 1) (TauCeti.cylinder C' (p, ht)) (Fin.last n) = ht := by simp
        rw [hlast]
        have hx' : revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) ∈ C' := by
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]; exact p.2
        have hpt : (⟨revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))),
            hx'⟩ : ↥C') = p := by
          ext l
          change revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) l = p.1 l
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]
        change ht = ξ i (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht))))
        dsimp only [ξ]
        rw [dite_eq_left hx']
        exact ((hpsec : D.root i p = ht).symm.trans (congrArg (D.root i) hpt.symm))
    · refine ⟨TauCeti.cylinder C' '' TauCeti.sectorSet D.root j,
        TauCeti.image_cylinder_sectorSet_mem_stackCells j, ?_⟩
      ext w
      constructor
      · rintro ⟨z, ⟨hzC, hz1, hz2⟩, rfl⟩
        have hzC' : Fin.tail (revCoord (n + 1) z) ∈ C' := by
          rw [tail_revCoord]; exact Set.mem_image_of_mem _ hzC
        refine ⟨(⟨Fin.tail (revCoord (n + 1) z), hzC'⟩, revCoord (n + 1) z 0), ?_, ?_⟩
        · rw [TauCeti.mem_sectorSet]
          have h0 : revCoord (n + 1) z 0 = z (Fin.last n) := by simp
          have hpt : ∀ i, D.root i ⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ = ξ i (Fin.init z) := by
            intro i
            have hx' : revCoord n (Fin.init z) ∈ C' := Set.mem_image_of_mem _ hzC
            have hsub :
                (⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ : ↥C') = ⟨revCoord n (Fin.init z), hx'⟩ :=
              Subtype.ext (tail_revCoord z)
            change D.root i ⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ =
              if hx : revCoord n (Fin.init z) ∈ C' then
                D.root i ⟨revCoord n (Fin.init z), hx⟩
              else 0
            rw [hsub, dite_eq_left hx']
          exact ⟨fun i hi ↦ by rw [h0, hpt i]; exact hz1 i hi,
            fun i hi ↦ by rw [h0, hpt i]; exact hz2 i hi⟩
        · ext l; cases l using Fin.cases with
          | zero => simp
          | succ m =>
            rw [TauCeti.cylinder_apply_succ]
            rfl
      · rintro ⟨⟨p, ht⟩, hpsec, rfl⟩
        have hp' : Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht))) ∈
            connectedComponentIn S₀ x₀ := by
          rw [init_revCoord, TauCeti.tail_cylinder]
          obtain ⟨u, huC, hu⟩ := p.2
          rwa [← hu, revCoord_involutive]
        have hx' : revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) ∈ C' := by
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]; exact p.2
        have hsub : (⟨revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))),
            hx'⟩ : ↥C') = p := by
          ext l
          change revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) l = p.1 l
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]
        have hpt : ∀ i, ξ i (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) =
            D.root i p := by
          intro i; change (if hx : revCoord n _ ∈ C' then D.root i ⟨_, hx⟩ else 0) = D.root i p
          rw [dite_eq_left hx']
          exact congrArg (D.root i) hsub
        have hlast : revCoord (n + 1) (TauCeti.cylinder C' (p, ht)) (Fin.last n) = ht := by simp
        refine ⟨revCoord (n + 1) (TauCeti.cylinder C' (p, ht)), ⟨hp', fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
          revCoord_involutive _⟩
        · rw [hpt i, hlast]; exact (TauCeti.mem_sectorSet.mp hpsec).1 i hi
        · rw [hpt i, hlast]; exact (TauCeti.mem_sectorSet.mp hpsec).2 i hi
  refine ⟨hC_conn, hC_sa, D.count, ξ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hcont' : ContinuousOn (fun y ↦ if hy : y ∈ C' then D.root i ⟨y, hy⟩ else 0) C' := by
      have hc := D.continuous_root i
      rw [continuousOn_iff_continuous_domRestrict]
      exact hc.congr fun y ↦ by simp [y.2]
    exact (hcont'.comp (revCoord n).continuous.continuousOn fun _ hx ↦
      Set.mem_image_of_mem _ hx).congr fun x hx ↦ by
        have hx' : revCoord n x ∈ C' := Set.mem_image_of_mem _ hx
        simp [ξ, hx']
  · intro i
    have hsec : TauCeti.IsSemialgebraic (TauCeti.cylinder C' '' TauCeti.sectionSet D.root i) :=
      hD_stack.isSemialgebraic_sectionSet i
    have h1 := isSemialgebraic_eval_snoc_root hC_sa
      (fun x ↦ D.root i ⟨revCoord n x.1, Set.mem_image_of_mem _ x.2⟩) (by
        convert hsec using 1
        ext z; simp only [Set.mem_image, TauCeti.mem_sectionSet]
        constructor
        · rintro ⟨⟨p, ht⟩, hpt, rfl⟩
          refine ⟨⟨p, ht⟩, ?_, rfl⟩
          have hsub2 : (⟨revCoord n (revCoord n p.1), Set.mem_image_of_mem _ (by
              obtain ⟨u, hu, hu'⟩ := p.2; rwa [← hu', revCoord_involutive])⟩ : ↥C') = p := by
            apply Subtype.ext; exact revCoord_involutive _
          change D.root i p = ht
          rw [← hsub2]; exact hpt
        · rintro ⟨⟨p, ht⟩, hpt, rfl⟩
          refine ⟨⟨p, ht⟩, ?_, rfl⟩
          have hsub2 : (⟨revCoord n (revCoord n p.1), Set.mem_image_of_mem _ (by
              obtain ⟨u, hu, hu'⟩ := p.2; rwa [← hu', revCoord_involutive])⟩ : ↥C') = p := by
            apply Subtype.ext; exact revCoord_involutive _
          change D.root i ⟨revCoord n (revCoord n p.1), _⟩ = ht
          rw [hsub2]; exact hpt)
    refine h1.congr fun x hx ↦ funext fun _ ↦ ?_
    have hx' : revCoord n x ∈ C' := Set.mem_image_of_mem _ hx
    simp only [ξ, hx', hx, ↓reduceDIte]
  · intro x hx i₁ i₂ hi
    have hx' : revCoord n x ∈ C' := Set.mem_image_of_mem _ hx
    simp only [ξ, hx', ↓reduceDIte]
    exact D.strictMono_root ⟨revCoord n x, hx'⟩ hi
  · intro x hx
    have hx' : revCoord n x ∈ C' := Set.mem_image_of_mem _ hx
    have hr := D.range_root ⟨revCoord n x, hx'⟩
    ext t
    simp only [Set.mem_range, ξ, hx', ↓reduceDIte]
    rw [Set.ext_iff] at hr
    have hrt := hr t
    simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists] at hrt
    rw [hrt]
    have heval₂_eq : MvPolynomial.eval₂Hom (RingHom.id ℝ) (revCoord n x) =
        MvPolynomial.eval (revCoord n x) := by
      ext p <;> simp
    constructor
    · rintro ⟨g, hgF, hg0, hgroot⟩
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hgF
      obtain ⟨f, hfL, rfl⟩ := Finset.mem_image.mp hf'
      refine ⟨f, hfL, ?_, ?_⟩
      · rwa [heval₂_eq] at hg0
      · have hval := Polynomial.IsRoot.eq_zero hgroot
        rw [MvPolynomial.polynomial_eval_map_finSuccEquiv, MvPolynomial.eval₂_id,
          ← revCoord_snoc, ← eval_revPoly, revPoly_revPoly] at hval
        exact hval
    · rintro ⟨f, hfL, hf0, hfeval⟩
      have hfF : MvPolynomial.finSuccEquiv ℝ n (revPoly f) ∈ F :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hfL)
      refine ⟨_, hfF, ?_, ?_⟩
      · rwa [heval₂_eq]
      · change ((MvPolynomial.finSuccEquiv ℝ n (revPoly f)).map
          (MvPolynomial.eval₂Hom (RingHom.id ℝ) (revCoord n x))).eval t = 0
        rw [MvPolynomial.polynomial_eval_map_finSuccEquiv, MvPolynomial.eval₂_id,
          ← revCoord_snoc, ← eval_revPoly, revPoly_revPoly]
        exact hfeval
  · intro E hE f hfL
    have hfF : MvPolynomial.finSuccEquiv ℝ n (revPoly f) ∈ F :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hfL)
    obtain ⟨E', hE', heq⟩ := h_stack_eq E hE
    have hsign' :
        TauCeti.SignInvariant (fun y ↦ MvPolynomial.eval₂ (RingHom.id ℝ) y (revPoly f)) E' :=
      D.signInvariant_eval₂_of_mem_stackCells (φ := RingHom.id ℝ) hfF hE'
    rw [← heq, TauCeti.signInvariant_def] at hsign'
    rw [TauCeti.signInvariant_def]
    intro x hx y hy
    simpa [eval_revPoly] using hsign' (revCoord (n + 1) x) (Set.mem_image_of_mem _ hx)
      (revCoord (n + 1) y) (Set.mem_image_of_mem _ hy)
  · have hpd := TauCeti.pairwiseDisjoint_stackCells (C := C') (θ := D.root)
      fun x ↦ (D.strictMono_root x).injective
    rintro E₁ hE₁ E₂ hE₂ hne
    rw [onFun, id, Set.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨E₁', hE₁', heq₁⟩ := h_stack_eq E₁ hE₁
    obtain ⟨E₂', hE₂', heq₂⟩ := h_stack_eq E₂ hE₂
    have hne' : E₁' ≠ E₂' := fun h ↦ hne ((revCoord (n + 1)).injective.image_injective
      (heq₁.trans (h ▸ heq₂.symm)))
    exact Set.disjoint_left.mp (hpd hE₁' hE₂' hne')
      (heq₁ ▸ Set.mem_image_of_mem _ hy₁) (heq₂ ▸ Set.mem_image_of_mem _ hy₂)
  · ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
    refine ⟨?_, fun hyC ↦ ?_⟩
    · rintro ⟨E, hE, hyE⟩
      rcases mem_snocStackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hyE.1
      · exact hyE.1
    · have hyC' : Fin.tail (revCoord (n + 1) y) ∈ C' := by
        rw [tail_revCoord]; exact Set.mem_image_of_mem _ hyC
      have hcov : revCoord (n + 1) y ∈ ⋃₀ TauCeti.stackCells C' D.root := by
        rw [TauCeti.sUnion_stackCells fun x ↦ (D.strictMono_root x).monotone]
        exact hyC'
      obtain ⟨E', hE', hyE'⟩ := Set.mem_sUnion.mp hcov
      rcases TauCeti.mem_stackCells.mp hE' with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨snocGraphCell _ (ξ i), Or.inl ⟨i, rfl⟩, hyC, ?_⟩
        obtain ⟨⟨p, ht⟩, hwsec, hcyl⟩ := hyE'
        rw [TauCeti.mem_sectionSet] at hwsec
        have hy0 : revCoord (n + 1) y 0 = ht := by rw [← hcyl]; simp
        have htailp : Fin.tail (revCoord (n + 1) y) = p.1 := by rw [← hcyl]; simp
        have hpt : (⟨revCoord n (Fin.init y), Set.mem_image_of_mem _ hyC⟩ : ↥C') = p :=
          Subtype.ext ((tail_revCoord y).symm.trans htailp)
        have hlast : y (Fin.last n) = revCoord (n + 1) y 0 := by simp
        have hht : ht = D.root i p := hwsec.symm
        rw [hlast, hy0, hht]
        have hx' : revCoord n (Fin.init y) ∈ C' := Set.mem_image_of_mem _ hyC
        simp only [ξ, hx', ↓reduceDIte, hpt]
      · refine ⟨snocBandCell _ ξ j, Or.inr ⟨j, rfl⟩, hyC, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
        · obtain ⟨⟨p, ht⟩, hwsec, hcyl⟩ := hyE'
          have hy0 : revCoord (n + 1) y 0 = ht := by rw [← hcyl]; simp
          have htailp : Fin.tail (revCoord (n + 1) y) = p.1 := by rw [← hcyl]; simp
          have hpt : (⟨revCoord n (Fin.init y), Set.mem_image_of_mem _ hyC⟩ : ↥C') = p :=
            Subtype.ext ((tail_revCoord y).symm.trans htailp)
          have hlast : y (Fin.last n) = revCoord (n + 1) y 0 := by simp
          have hx' : revCoord n (Fin.init y) ∈ C' := Set.mem_image_of_mem _ hyC
          rw [hlast, hy0]
          simpa only [ξ, hx', ↓reduceDIte, hpt] using (TauCeti.mem_sectorSet.mp hwsec).1 l hl
        · obtain ⟨⟨p, ht⟩, hwsec, hcyl⟩ := hyE'
          have hy0 : revCoord (n + 1) y 0 = ht := by rw [← hcyl]; simp
          have htailp : Fin.tail (revCoord (n + 1) y) = p.1 := by rw [← hcyl]; simp
          have hpt : (⟨revCoord n (Fin.init y), Set.mem_image_of_mem _ hyC⟩ : ↥C') = p :=
            Subtype.ext ((tail_revCoord y).symm.trans htailp)
          have hlast : y (Fin.last n) = revCoord (n + 1) y 0 := by simp
          have hx' : revCoord n (Fin.init y) ∈ C' := Set.mem_image_of_mem _ hyC
          rw [hlast, hy0]
          simpa only [ξ, hx', ↓reduceDIte, hpt] using (TauCeti.mem_sectorSet.mp hwsec).2 l hl

/-- Iterated projection `L^(n - k) ⊆ ℝ[X_1, …, X_k]` for `k ≤ n`, where `L^(0) = L` and
`L^(j+1) = PROJ(L^(j))`. -/
noncomputable def iteratedProjPolyAt :
    ∀ {n : ℕ} (k : ℕ), k ≤ n → Finset (MvPolynomial (Fin n) ℝ) → Finset (MvPolynomial (Fin k) ℝ)
  | 0, 0, _, L => L
  | n + 1, k, hk, L =>
    if hkn : k = n + 1 then hkn ▸ L
    else iteratedProjPolyAt k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hk hkn)) (projPoly n L)

@[simp] theorem iteratedProjPolyAt_self {n : ℕ} (L : Finset (MvPolynomial (Fin n) ℝ)) :
    iteratedProjPolyAt n le_rfl L = L := by
  cases n <;> simp [iteratedProjPolyAt]

theorem iteratedProjPolyAt_lt {n k : ℕ} (hk : k ≤ n) (L : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    iteratedProjPolyAt k (Nat.le_succ_of_le hk) L = iteratedProjPolyAt k hk (projPoly n L) := by
  simp [iteratedProjPolyAt, Nat.ne_of_lt (Nat.lt_succ_of_le hk)]

end Projection

/-! ### Section 2: Cylindrical Algebraic Decomposition in `Fin.snoc` Coordinates (Theorem 3.1) -/

section SnocCAD

/-- A cylindrical algebraic decomposition `𝒞` of `Fin n → ℝ` ordered by `Fin.init` / `Fin.snoc`
(so higher-index coordinates are projected before lower-index coordinates). -/
def IsSnocCAD (n : ℕ) (𝒞 : Set (Set (Fin n → ℝ))) : Prop :=
  TauCeti.IsCAD n (Set.image (revCoord n) '' 𝒞)

theorem isSnocCAD_def (n : ℕ) (𝒞 : Set (Set (Fin n → ℝ))) :
    IsSnocCAD n 𝒞 = TauCeti.IsCAD n (Set.image (revCoord n) '' 𝒞) := rfl

namespace IsSnocCAD

variable {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))}

private lemma mem_rev_iff {E : Set (Fin n → ℝ)} :
    revCoord n '' E ∈ Set.image (revCoord n) '' 𝒞 ↔ E ∈ 𝒞 :=
  (revCoord n).injective.image_injective.mem_set_image

theorem finite (h : IsSnocCAD n 𝒞) : 𝒞.Finite := by
  have hfin : (Set.image (revCoord n) '' 𝒞).Finite := TauCeti.IsCAD.finite h
  exact hfin.of_finite_image (revCoord n).injective.image_injective.injOn

theorem isSemialgebraic (h : IsSnocCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    TauCeti.IsSemialgebraic E :=
  isSemialgebraic_image_revCoord.mp (TauCeti.IsCAD.isSemialgebraic h (mem_rev_iff.mpr hE))

theorem isConnected (h : IsSnocCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    IsConnected E := by
  have hc := TauCeti.IsCAD.isConnected h (mem_rev_iff.mpr hE)
  simpa [Set.image_image, revCoord_involutive] using
    hc.image (revCoord n) (revCoord n).continuous.continuousOn

theorem isLocallyClosed (h : IsSnocCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    IsLocallyClosed E := by
  have hlc := TauCeti.IsCAD.isLocallyClosed h (mem_rev_iff.mpr hE)
  have himg : E = revCoord n ⁻¹' (revCoord n '' E) := by
    ext x; simp
  rw [himg]; exact hlc.preimage (revCoord n).continuous

theorem isPartition (h : IsSnocCAD n 𝒞) : Setoid.IsPartition 𝒞 := by
  have hp := TauCeti.IsCAD.isPartition h
  refine PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ (fun y ↦ ?_) (fun h0 ↦ ?_)
  · intro E₁ hE₁ E₂ hE₂ hne
    have hd := hp.pairwiseDisjoint (mem_rev_iff.mpr hE₁) (mem_rev_iff.mpr hE₂)
      (fun h' ↦ hne ((revCoord n).injective.image_injective h'))
    rwa [onFun, id, id, Set.disjoint_image_iff (revCoord n).injective] at hd
  · obtain ⟨E', ⟨hE'𝒞, hyE'⟩, -⟩ := hp.2 (revCoord n y)
    obtain ⟨E, hE, rfl⟩ := hE'𝒞
    exact ⟨E, hE, (revCoord n).injective.mem_set_image.mp hyE'⟩
  · exact not_nonempty_empty (h.isConnected h0).nonempty

theorem image_init {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsSnocCAD (n + 1) 𝒞) :
    IsSnocCAD n (Set.image Fin.init '' 𝒞) := by
  rw [isSnocCAD_def] at h ⊢
  have htail := TauCeti.IsCAD.image_tail h
  convert htail using 1
  ext C
  simp only [Set.mem_image]
  constructor
  · rintro ⟨D, ⟨E, hE, rfl⟩, rfl⟩
    refine ⟨revCoord (n + 1) '' E, ⟨E, hE, rfl⟩, ?_⟩
    ext w; simp only [Set.mem_image]
    exact ⟨fun ⟨y, ⟨u, hu, huy⟩, hy⟩ ↦ ⟨Fin.init u, ⟨u, hu, rfl⟩, by
        rw [← hy, ← huy, tail_revCoord]⟩,
      fun ⟨v, ⟨u, hu, huv⟩, hv⟩ ↦ ⟨revCoord (n + 1) u, ⟨u, hu, rfl⟩, by
        rw [tail_revCoord, huv, hv]⟩⟩
  · rintro ⟨D, ⟨E, hE, rfl⟩, rfl⟩
    refine ⟨Fin.init '' E, ⟨E, hE, rfl⟩, ?_⟩
    ext w; simp only [Set.mem_image]
    exact ⟨fun ⟨y, ⟨u, hu, huy⟩, hy⟩ ↦ ⟨revCoord (n + 1) u, ⟨u, hu, rfl⟩, by
        rw [tail_revCoord, huy, hy]⟩,
      fun ⟨y, ⟨u, hu, huy⟩, hy⟩ ↦ ⟨Fin.init u, ⟨u, hu, rfl⟩, by
        rw [← hy, ← huy, tail_revCoord]⟩⟩

theorem sUnion_sep_subset (h : IsSnocCAD n 𝒞) {s : Set (Fin n → ℝ)}
    (hs : ∀ E ∈ 𝒞, E ⊆ s ∨ Disjoint E s) : ⋃₀ {E ∈ 𝒞 | E ⊆ s} = s := by
  refine Set.Subset.antisymm (Set.sUnion_subset fun _ hE ↦ hE.2) fun y hy ↦ ?_
  obtain ⟨E, hE, hyE⟩ := Set.mem_sUnion.mp (h.isPartition.sUnion_eq_univ ▸ Set.mem_univ y)
  exact ⟨E, ⟨hE, (hs E hE).resolve_right fun hd ↦ Set.disjoint_left.mp hd hyE hy⟩, hyE⟩

/-- For a `Fin.snoc` CAD of `ℝ^1`, every cell is either a singleton or an open interval/ray. -/
theorem isSnocCAD_fin_one_cell_spec {𝒞 : Set (Set (Fin 1 → ℝ))} (h : IsSnocCAD 1 𝒞)
    {C : Set (Fin 1 → ℝ)} (hC : C ∈ 𝒞) :
    (∃ a : ℝ, C = {fun _ ↦ a}) ∨
      {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}.IsOpenIntervalOrRay := by
  rw [isSnocCAD_def] at h
  have hC' : revCoord 1 '' C ∈ Set.image (revCoord 1) '' 𝒞 := mem_rev_iff.mpr hC
  generalize hS : Set.image (revCoord 1) '' 𝒞 = S at h hC'
  cases h with
  | @succ _ 𝒟 k θ h𝒟 hθ =>
    obtain ⟨B, hB, hBC⟩ := Set.mem_iUnion₂.mp hC'
    have hB_univ : B = Set.univ := by
      have := TauCeti.isCAD_zero_iff.mp h𝒟
      rwa [this, Set.mem_singleton_iff] at hB
    subst hB_univ
    let c : Fin (k Set.univ) → ℝ := fun i ↦ θ Set.univ i ⟨0, Set.mem_univ _⟩
    have hC_eq : C = revCoord 1 '' (revCoord 1 '' C) := by
      rw [Set.image_image]; ext x; simp [revCoord_involutive]
    rcases TauCeti.mem_stackCells.mp hBC with ⟨i, hi⟩ | ⟨j, hj⟩
    · left; refine ⟨c i, ?_⟩
      rw [hC_eq, ← hi]
      ext x
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨⟨p, ht⟩, hpsec, rfl⟩, rfl⟩
        rw [TauCeti.mem_sectionSet] at hpsec
        ext l
        have hp0 : p = ⟨0, Set.mem_univ _⟩ := Subsingleton.elim _ _
        have hy0 : TauCeti.cylinder Set.univ (p, ht) 0 = ht := by simp
        have hht : ht = θ Set.univ i p := hpsec.symm
        rw [revCoord_apply, Subsingleton.elim (Fin.rev l) 0, hy0, hht, hp0]
      · rintro rfl
        refine ⟨fun _ ↦ c i, ⟨(⟨0, Set.mem_univ _⟩, c i), ?_, ?_⟩, ?_⟩
        · rw [TauCeti.mem_sectionSet]
        · ext l; cases l using Fin.cases with
          | zero => simp [c]
          | succ m => exact Fin.elim0 m
        · ext l; simp
    · right
      have hsec_eq : {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} =
          {t : ℝ | (⟨0, Set.mem_univ _⟩, t) ∈ TauCeti.sectorSet (θ Set.univ) j} := by
        rw [hC_eq, ← hj]
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        refine ⟨?_, fun ht ↦ ⟨revCoord 1 (fun _ ↦ t), ?_, revCoord_involutive _⟩⟩
        · rintro ⟨y, ⟨⟨p, hs⟩, hpsec, rfl⟩, hyrev⟩
          have hy0 : TauCeti.cylinder Set.univ (p, hs) 0 = hs := by simp
          have hst : hs = t := by
            have := congrFun hyrev 0
            simpa [revCoord_apply, hy0] using this
          have hp0 : p = ⟨0, Set.mem_univ _⟩ := Subsingleton.elim _ _
          rwa [← hst, ← hp0]
        · refine ⟨(⟨0, Set.mem_univ _⟩, t), ht, ?_⟩
          ext l; cases l using Fin.cases with
          | zero => simp
          | succ m => exact Fin.elim0 m
      rw [hsec_eq]
      have hm : ∀ x, Monotone fun i ↦ θ Set.univ i x :=
        fun x ↦ ((hθ Set.univ hB).strictMono x).monotone
      have sectorSet_isOpen : ∀ (m : ℕ) (θ' : Fin m → ↥(Set.univ : Set (Fin 0 → ℝ)) → ℝ)
          (_ : ∀ x, Monotone fun i ↦ θ' i x) (j' : Fin (m + 1)),
          {t : ℝ | (⟨0, Set.mem_univ _⟩, t) ∈ TauCeti.sectorSet θ' j'}.IsOpenIntervalOrRay := by
        intro m θ' hm' j'
        cases m with
        | zero =>
          have : {t : ℝ | (⟨0, Set.mem_univ _⟩, t) ∈ TauCeti.sectorSet θ' j'} = Set.univ := by
            ext t; simp
          rw [this]; exact .univ
        | succ m =>
          cases j' using Fin.cases with
          | zero =>
            rw [TauCeti.sectorSet_zero hm']
            have : {t : ℝ | (⟨0, Set.mem_univ _⟩, t) ∈
                {z : ↥(Set.univ : Set (Fin 0 → ℝ)) × ℝ |
                  z.2 < θ' (0 : Fin (m + 1)) z.1}} =
                Set.Iio (θ' (0 : Fin (m + 1)) ⟨0, Set.mem_univ _⟩) := rfl
            rw [this]; exact .Iio _
          | succ j'' =>
            cases j'' using Fin.lastCases with
            | last =>
              rw [Fin.succ_last, TauCeti.sectorSet_last hm']
              have : {t : ℝ | (⟨0, Set.mem_univ _⟩, t) ∈
                  {z : ↥(Set.univ : Set (Fin 0 → ℝ)) × ℝ |
                    θ' (Fin.last m) z.1 < z.2}} =
                  Set.Ioi (θ' (Fin.last m) ⟨0, Set.mem_univ _⟩) := rfl
              rw [this]; exact .Ioi _
            | cast i =>
              rw [TauCeti.sectorSet_castSucc_succ hm' i]
              have : {t : ℝ | (⟨0, Set.mem_univ _⟩, t) ∈
                  {z : ↥(Set.univ : Set (Fin 0 → ℝ)) × ℝ |
                    θ' i.castSucc z.1 < z.2 ∧ z.2 < θ' i.succ z.1}} =
                  Set.Ioo (θ' i.castSucc ⟨0, Set.mem_univ _⟩)
                    (θ' i.succ ⟨0, Set.mem_univ _⟩) := rfl
              rw [this]; exact .Ioo _ _
      exact sectorSet_isOpen (k Set.univ) (θ Set.univ) hm j

/-- In a `Fin.snoc` CAD of `ℝ^{n+1}`, over every projected cell `C ∈ Fin.init '' 𝒞` there exist
finitely many continuous semialgebraic functions `ξ_0 < ⋯ < ξ_{r-1} : C → ℝ` whose graph and
band cells are exactly `{E ∈ 𝒞 | Fin.init '' E = C}`. -/
theorem exists_snocStackCells {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsSnocCAD (n + 1) 𝒞)
    {C : Set (Fin n → ℝ)} (hC : C ∈ Set.image Fin.init '' 𝒞) :
    ∃ (r : ℕ) (ξ : Fin r → (Fin n → ℝ) → ℝ),
      (∀ i, ContinuousOn (ξ i) C) ∧
      (∀ i, TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ i x) C) ∧
      (∀ x ∈ C, StrictMono fun i ↦ ξ i x) ∧
      {E ∈ 𝒞 | Fin.init '' E = C} = snocStackCells C ξ := by
  classical
  have hCsa : TauCeti.IsSemialgebraic C := h.image_init.isSemialgebraic hC
  rw [isSnocCAD_def] at h
  obtain ⟨_, hstack⟩ := TauCeti.isCAD_succ_iff_exists_isSemialgebraicStack.mp h
  let C' := revCoord n '' C
  have hC' : C' ∈ Set.image Fin.tail '' (Set.image (revCoord (n + 1)) '' 𝒞) := by
    obtain ⟨E, hE𝒞, rfl⟩ := hC
    refine ⟨revCoord (n + 1) '' E, ⟨E, hE𝒞, rfl⟩, ?_⟩
    ext w; simp only [Set.mem_image, C']
    exact ⟨fun ⟨y, ⟨u, hu, huy⟩, hy⟩ ↦ ⟨Fin.init u, ⟨u, hu, rfl⟩, by
        rw [← hy, ← huy, tail_revCoord]⟩,
      fun ⟨v, ⟨u, hu, huv⟩, hv⟩ ↦ ⟨revCoord (n + 1) u, ⟨u, hu, rfl⟩, by
        rw [tail_revCoord, huv, hv]⟩⟩
  obtain ⟨r, θ, hθ, hstack_eq⟩ := hstack C' hC'
  let ξ : Fin r → (Fin n → ℝ) → ℝ := fun i x ↦
    if hx : revCoord n x ∈ C' then θ i ⟨revCoord n x, hx⟩ else 0
  have hξ_eq : ∀ i x (hx : revCoord n x ∈ C'), ξ i x = θ i ⟨revCoord n x, hx⟩ :=
    fun i x hx ↦ dite_eq_left hx
  refine ⟨r, ξ, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont' : Continuous fun x : C ↦
        θ i ⟨revCoord n x.1, Set.mem_image_of_mem _ x.2⟩ :=
      (hθ.continuous i).comp (((revCoord n).continuous.comp continuous_subtype_val).subtype_mk _)
    exact hcont'.congr fun x ↦ by simp [ξ, C']
  · intro i
    have hsec : TauCeti.IsSemialgebraic (TauCeti.cylinder C' '' TauCeti.sectionSet θ i) :=
      hθ.isSemialgebraic_sectionSet i
    have h1 := isSemialgebraic_eval_snoc_root hCsa
      (fun x ↦ θ i ⟨revCoord n x.1, Set.mem_image_of_mem _ x.2⟩) (by
        convert hsec using 1
        ext z; simp only [Set.mem_image, TauCeti.mem_sectionSet]
        constructor
        · rintro ⟨⟨p, ht⟩, hpt, rfl⟩
          refine ⟨⟨p, ht⟩, ?_, rfl⟩
          have hsub2 : (⟨revCoord n (revCoord n p.1), Set.mem_image_of_mem _ (by
              obtain ⟨u, hu, hu'⟩ := p.2; rwa [← hu', revCoord_involutive])⟩ : ↥C') = p := by
            apply Subtype.ext; exact revCoord_involutive _
          change θ i p = ht
          rw [← hsub2]; exact hpt
        · rintro ⟨⟨p, ht⟩, hpt, rfl⟩
          refine ⟨⟨p, ht⟩, ?_, rfl⟩
          have hsub2 : (⟨revCoord n (revCoord n p.1), Set.mem_image_of_mem _ (by
              obtain ⟨u, hu, hu'⟩ := p.2; rwa [← hu', revCoord_involutive])⟩ : ↥C') = p := by
            apply Subtype.ext; exact revCoord_involutive _
          change θ i ⟨revCoord n (revCoord n p.1), _⟩ = ht
          rw [hsub2]; exact hpt)
    refine h1.congr fun x hx ↦ funext fun _ ↦ ?_
    have hx' : revCoord n x ∈ C' := Set.mem_image_of_mem _ hx
    simp only [ξ, hx', hx, ↓reduceDIte]
  · intro x hx i₁ i₂ hi
    have hx' : revCoord n x ∈ C' := Set.mem_image_of_mem _ hx
    simp only [ξ, hx', ↓reduceDIte]
    exact hθ.strictMono ⟨revCoord n x, hx'⟩ hi
  · ext E
    simp only [Set.mem_ofPred_eq]
    have hE_rev : (E ∈ 𝒞 ∧ Fin.init '' E = C) ↔
        (revCoord (n + 1) '' E ∈ Set.image (revCoord (n + 1)) '' 𝒞 ∧
          Fin.tail '' (revCoord (n + 1) '' E) = C') := by
      rw [mem_rev_iff]
      refine and_congr_right fun _ ↦ ?_
      have himg : Fin.tail '' (revCoord (n + 1) '' E) = revCoord n '' (Fin.init '' E) := by
        ext w; simp only [Set.mem_image]
        exact ⟨fun ⟨y, ⟨u, hu, huy⟩, hy⟩ ↦ ⟨Fin.init u, ⟨u, hu, rfl⟩, by
            rw [← hy, ← huy, tail_revCoord]⟩,
          fun ⟨v, ⟨u, hu, huv⟩, hv⟩ ↦ ⟨revCoord (n + 1) u, ⟨u, hu, rfl⟩, by
            rw [tail_revCoord, huv, hv]⟩⟩
      rw [himg]
      exact ⟨fun h1 ↦ congrArg (revCoord n '' ·) h1,
        fun h1 ↦ (revCoord n).injective.image_injective h1⟩
    rw [hE_rev]
    have hmem_stack : (revCoord (n + 1) '' E ∈ Set.image (revCoord (n + 1)) '' 𝒞 ∧
        Fin.tail '' (revCoord (n + 1) '' E) = C') ↔
        revCoord (n + 1) '' E ∈ TauCeti.stackCells C' θ :=
      Set.ext_iff.mp hstack_eq (revCoord (n + 1) '' E)
    rw [hmem_stack]
    have himg_sec : ∀ i : Fin r,
        revCoord (n + 1) '' snocGraphCell C (ξ i) =
          TauCeti.cylinder C' '' TauCeti.sectionSet θ i := by
      intro i
      ext w
      simp only [Set.mem_image, TauCeti.mem_sectionSet]
      constructor
      · rintro ⟨z, ⟨hzC, hzlast⟩, rfl⟩
        have hzC' : Fin.tail (revCoord (n + 1) z) ∈ C' := by
          rw [tail_revCoord]; exact Set.mem_image_of_mem _ hzC
        refine ⟨(⟨Fin.tail (revCoord (n + 1) z), hzC'⟩, revCoord (n + 1) z 0), ?_, ?_⟩
        · have h0 : revCoord (n + 1) z 0 = z (Fin.last n) := by simp
          change θ i ⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ = revCoord (n + 1) z 0
          rw [h0, hzlast]
          have hx' : revCoord n (Fin.init z) ∈ C' := Set.mem_image_of_mem _ hzC
          have hsub :
              (⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ : ↥C') = ⟨revCoord n (Fin.init z), hx'⟩ :=
            Subtype.ext (tail_revCoord z)
          rw [hsub, hξ_eq i _ hx']
        · ext l; cases l using Fin.cases with
          | zero => simp
          | succ m =>
            rw [TauCeti.cylinder_apply_succ]
            rfl
      · rintro ⟨⟨p, ht⟩, hwsec, rfl⟩
        have hwC : Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht))) ∈ C := by
          obtain ⟨u, huC, hu⟩ := p.2
          rw [init_revCoord, TauCeti.tail_cylinder, ← hu, revCoord_involutive]; exact huC
        refine ⟨revCoord (n + 1) (TauCeti.cylinder C' (p, ht)), ⟨hwC, ?_⟩, revCoord_involutive _⟩
        have h0 : revCoord (n + 1) (TauCeti.cylinder C' (p, ht)) (Fin.last n) = ht := by simp
        have hx' : revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) ∈ C' := by
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]; exact p.2
        have hsub : (⟨revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))),
            hx'⟩ : ↥C') = p := by
          ext j
          change revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) j = p.1 j
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]
        rw [h0, hξ_eq i _ hx']
        exact ((hwsec : θ i p = ht).symm.trans (congrArg (θ i) hsub.symm))
    have himg_band : ∀ j : Fin (r + 1),
        revCoord (n + 1) '' snocBandCell C ξ j =
          TauCeti.cylinder C' '' TauCeti.sectorSet θ j := by
      intro j
      ext w
      simp only [Set.mem_image, TauCeti.mem_sectorSet]
      constructor
      · rintro ⟨z, ⟨hzC, h1, h2⟩, rfl⟩
        have hzC' : Fin.tail (revCoord (n + 1) z) ∈ C' := by
          rw [tail_revCoord]; exact Set.mem_image_of_mem _ hzC
        refine ⟨(⟨Fin.tail (revCoord (n + 1) z), hzC'⟩, revCoord (n + 1) z 0),
          ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩, ?_⟩
        · have h0 : revCoord (n + 1) z 0 = z (Fin.last n) := by simp
          have hx' : revCoord n (Fin.init z) ∈ C' := Set.mem_image_of_mem _ hzC
          have hsub :
              (⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ : ↥C') = ⟨revCoord n (Fin.init z), hx'⟩ :=
            Subtype.ext (tail_revCoord z)
          change θ l ⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ < revCoord (n + 1) z 0
          rw [hsub, ← hξ_eq l _ hx', h0]
          exact h1 l hl
        · have h0 : revCoord (n + 1) z 0 = z (Fin.last n) := by simp
          have hx' : revCoord n (Fin.init z) ∈ C' := Set.mem_image_of_mem _ hzC
          have hsub :
              (⟨Fin.tail (revCoord (n + 1) z), hzC'⟩ : ↥C') = ⟨revCoord n (Fin.init z), hx'⟩ :=
            Subtype.ext (tail_revCoord z)
          change revCoord (n + 1) z 0 < θ l ⟨Fin.tail (revCoord (n + 1) z), hzC'⟩
          rw [hsub, ← hξ_eq l _ hx', h0]
          exact h2 l hl
        · ext l; cases l using Fin.cases with
          | zero => simp
          | succ m =>
            rw [TauCeti.cylinder_apply_succ]
            rfl
      · rintro ⟨⟨p, ht⟩, hwsec, rfl⟩
        have hwC : Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht))) ∈ C := by
          obtain ⟨u, huC, hu⟩ := p.2
          rw [init_revCoord, TauCeti.tail_cylinder, ← hu, revCoord_involutive]; exact huC
        have hx' : revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) ∈ C' := by
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]; exact p.2
        have hsub : (⟨revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))),
            hx'⟩ : ↥C') = p := by
          ext j
          change revCoord n (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) j = p.1 j
          rw [init_revCoord, TauCeti.tail_cylinder, revCoord_involutive]
        have hpt : ∀ l, ξ l (Fin.init (revCoord (n + 1) (TauCeti.cylinder C' (p, ht)))) =
            θ l p := fun l ↦ (hξ_eq l _ hx').trans (congrArg (θ l) hsub)
        have h0 : revCoord (n + 1) (TauCeti.cylinder C' (p, ht)) (Fin.last n) = ht := by simp
        refine ⟨revCoord (n + 1) (TauCeti.cylinder C' (p, ht)),
          ⟨hwC, fun l hl ↦ ?_, fun l hl ↦ ?_⟩, revCoord_involutive _⟩
        · rw [hpt l, h0]; exact hwsec.1 l hl
        · rw [hpt l, h0]; exact hwsec.2 l hl
    rw [TauCeti.mem_stackCells, mem_snocStackCells]
    constructor
    · intro hE'
      rcases hE' with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨i, (revCoord (n + 1)).injective.image_injective ((himg_sec i).trans hi)⟩
      · exact Or.inr ⟨j, (revCoord (n + 1)).injective.image_injective ((himg_band j).trans hj)⟩
    · intro hE'
      rcases hE' with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, (himg_sec i).symm⟩
      · exact Or.inr ⟨j, (himg_band j).symm⟩

/-- Every cell `E` of a `Fin.snoc` CAD of `ℝ^n` is semialgebraically homeomorphic to an open cube
`(0, 1)^d` for `d ≤ n` (in fact `semialgebraicDim E = d`). -/
theorem exists_isSemialgebraicHomeomorph_openCube :
    ∀ {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))}, IsSnocCAD n 𝒞 →
      ∀ {E : Set (Fin n → ℝ)}, E ∈ 𝒞 →
        ∃ (d : ℕ) (ψ : ↥E ≃ₜ ↥(openCube d)),
          d ≤ n ∧ TauCeti.semialgebraicDim E = (d : WithBot ℕ∞) ∧
          IsSemialgebraicHomeomorph ψ
  | 0, 𝒞, h𝒞, E, hE => by
    have hE_univ : E = openCube 0 := by
      have hne := (h𝒞.isConnected hE).nonempty
      ext x; exact ⟨fun _ ↦ by simp, fun _ ↦ by
        obtain ⟨y, hy⟩ := hne
        rwa [Subsingleton.elim x y]⟩
    refine ⟨0, Homeomorph.setCongr hE_univ, le_rfl, ?_,
      isSemialgebraicHomeomorph_setCongr (h𝒞.isSemialgebraic hE) hE_univ⟩
    rw [hE_univ, openCube_zero, TauCeti.semialgebraicDim_univ]
  | n + 1, 𝒞, h𝒞, E, hE => by
    let C := Fin.init '' E
    have hC : C ∈ Set.image Fin.init '' 𝒞 := Set.mem_image_of_mem _ hE
    obtain ⟨r, ξ, hξ_cont, hξ_sa, hξ_mono, hstack⟩ := h𝒞.exists_snocStackCells hC
    obtain ⟨d, ψC, hd_le, _, hψC⟩ :=
      exists_isSemialgebraicHomeomorph_openCube h𝒞.image_init hC
    have hE_mem : E ∈ snocStackCells C ξ :=
      (Set.ext_iff.mp hstack E).mp ⟨hE, rfl⟩
    have hE_dim_eq : ∀ {d' : ℕ} (e : ↥E ≃ₜ ↥(openCube d')),
        TauCeti.semialgebraicDim E = (d' : WithBot ℕ∞) := fun e ↦ by
      have he_emb : Topology.IsOpenEmbedding (Subtype.val ∘ e) :=
        (isOpen_openCube _).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
      exact TauCeti.semialgebraicDim_eq_of_isOpenEmbedding (h𝒞.isConnected hE).nonempty he_emb
    rcases mem_snocStackCells.mp hE_mem with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨eG, heG⟩ := isSemialgebraicHomeomorph_snocGraphCell (hξ_cont i) (hξ_sa i)
      let ψ := ((Homeomorph.setCongr hi.symm).trans eG).trans ψC
      exact ⟨d, ψ, Nat.le_succ_of_le hd_le, hE_dim_eq ψ,
        ((isSemialgebraicHomeomorph_setCongr (h𝒞.isSemialgebraic hE) hi.symm).trans heG).trans
          hψC⟩
    · obtain ⟨eB, heB⟩ := isSemialgebraicHomeomorph_snocBandCell
        (h𝒞.image_init.isSemialgebraic hC) hξ_cont hξ_sa hξ_mono j
      obtain ⟨eL, heL⟩ := isSemialgebraicHomeomorph_snocProdIoo_lift hψC
      let ψ := ((Homeomorph.setCongr hj.symm).trans eB).trans eL
      exact ⟨d + 1, ψ, Nat.succ_le_succ hd_le, hE_dim_eq ψ,
        ((isSemialgebraicHomeomorph_setCongr (h𝒞.isSemialgebraic hE) hj.symm).trans heB).trans
          heL⟩

end IsSnocCAD

/-- Existence of a `Fin.snoc` CAD adapted to a finite polynomial family `L`. -/
theorem exists_snocCAD_signInvariant {n : ℕ} (L : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞 : Set (Set (Fin n → ℝ)), IsSnocCAD n 𝒞 ∧
      ∀ E ∈ 𝒞, IsPolySignInvariant L E := by
  obtain ⟨𝒟, h𝒟, hsign⟩ := TauCeti.exists_isCAD_signInvariant (L.image revPoly)
  refine ⟨Set.image (revCoord n) '' 𝒟, ?_, ?_⟩
  · rw [isSnocCAD_def]
    convert h𝒟 using 1
    ext E; simp [Set.image_image, revCoord_involutive]
  · rintro _ ⟨D, hD, rfl⟩ f hfL
    have hsi := hsign (revPoly f) (Finset.mem_image_of_mem _ hfL) D hD
    rw [TauCeti.signInvariant_def] at hsi ⊢
    rintro x ⟨ux, hux, rfl⟩ y ⟨uy, huy, rfl⟩
    simpa [← eval_revPoly] using hsi ux hux uy huy

private lemma exists_snocCAD_lift {n : ℕ} (L : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    {𝒟 : Set (Set (Fin n → ℝ))} (h𝒟 : IsSnocCAD n 𝒟)
    (hproj : ∀ C ∈ 𝒟, IsPolySignInvariant (projPoly n L) C) :
    ∃ 𝒞 : Set (Set (Fin (n + 1) → ℝ)), IsSnocCAD (n + 1) 𝒞 ∧
      Set.image Fin.init '' 𝒞 = 𝒟 ∧ ∀ E ∈ 𝒞, IsPolySignInvariant L E := by
  classical
  rw [isSnocCAD_def] at h𝒟
  obtain ⟨𝒞', h𝒞', htail, hsign⟩ := TauCeti.IsCAD.exists_succ_of_forall_exists_stack h𝒟
    (fun E ↦ ∀ f ∈ L, TauCeti.SignInvariant (fun y ↦ eval y (revPoly f)) E) fun C hC ↦ by
      have hC_conn := h𝒟.isConnected hC
      have hC_sa := h𝒟.isSemialgebraic hC
      obtain ⟨C₀, hC₀, hC₀_eq⟩ := hC
      have hC₀_sign := hproj C₀ hC₀
      obtain ⟨D⟩ := TauCeti.nonempty_delineation_of_signInvariant_collinsProjection
        (φ := RingHom.id ℝ) hC_conn.isPreconnected fun q hq ↦ by
          have hqP : revPoly q ∈ projPoly n L := Finset.mem_image_of_mem _ hq
          have hsi := hC₀_sign (revPoly q) hqP
          rw [TauCeti.signInvariant_def] at hsi ⊢
          intro x hx y hy
          have hx' : revCoord n x ∈ C₀ := by
            rw [← hC₀_eq] at hx; obtain ⟨u, hu, hu'⟩ := hx; rwa [← hu', revCoord_involutive]
          have hy' : revCoord n y ∈ C₀ := by
            rw [← hC₀_eq] at hy; obtain ⟨u, hu, hu'⟩ := hy; rwa [← hu', revCoord_involutive]
          simpa [MvPolynomial.eval₂_id, ← eval_revPoly] using hsi _ hx' _ hy'
      refine ⟨D.count, D.root, D.isSemialgebraicStack hC_sa, fun E hE f hfL ↦ ?_⟩
      simpa only [MvPolynomial.eval₂_id] using
        D.signInvariant_eval₂_of_mem_stackCells
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hfL)) hE
  refine ⟨Set.image (revCoord (n + 1)) '' 𝒞', ?_, ?_, ?_⟩
  · rw [isSnocCAD_def]
    convert h𝒞' using 1
    ext E; simp [Set.image_image, revCoord_involutive]
  · ext C
    simp only [Set.mem_image]
    constructor
    · rintro ⟨E, ⟨E', hE', rfl⟩, rfl⟩
      have himg : Fin.init '' (revCoord (n + 1) '' E') = revCoord n '' (Fin.tail '' E') := by
        ext w; simp only [Set.mem_image]
        exact ⟨fun ⟨y, ⟨u, hu, huy⟩, hy⟩ ↦ ⟨Fin.tail u, ⟨u, hu, rfl⟩, by
            rw [← hy, ← huy, init_revCoord]⟩,
          fun ⟨v, ⟨u, hu, huv⟩, hv⟩ ↦ ⟨revCoord (n + 1) u, ⟨u, hu, rfl⟩, by
            rw [init_revCoord, huv, hv]⟩⟩
      rw [himg]
      have htail_mem : Fin.tail '' E' ∈ Set.image (revCoord n) '' 𝒟 := by
        rw [← htail]; exact Set.mem_image_of_mem _ hE'
      obtain ⟨D, hD, hD_eq⟩ := htail_mem
      rwa [← hD_eq, Set.image_image, show (fun x ↦ revCoord n (revCoord n x)) = id from
        funext revCoord_involutive, Set.image_id]
    · intro hC
      have hC' : revCoord n '' C ∈ Set.image Fin.tail '' 𝒞' := by
        rw [htail]; exact Set.mem_image_of_mem _ hC
      obtain ⟨E', hE', hE'tail⟩ := hC'
      refine ⟨revCoord (n + 1) '' E', ⟨E', hE', rfl⟩, ?_⟩
      have himg : Fin.init '' (revCoord (n + 1) '' E') = revCoord n '' (Fin.tail '' E') := by
        ext w; simp only [Set.mem_image]
        exact ⟨fun ⟨y, ⟨u, hu, huy⟩, hy⟩ ↦ ⟨Fin.tail u, ⟨u, hu, rfl⟩, by
            rw [← hy, ← huy, init_revCoord]⟩,
          fun ⟨v, ⟨u, hu, huv⟩, hv⟩ ↦ ⟨revCoord (n + 1) u, ⟨u, hu, rfl⟩, by
            rw [init_revCoord, huv, hv]⟩⟩
      rw [himg, hE'tail, Set.image_image]
      simp [revCoord_involutive]
  · rintro _ ⟨E', hE', rfl⟩ f hfL
    have hsi := hsign E' hE' f hfL
    rw [TauCeti.signInvariant_def] at hsi ⊢
    rintro x ⟨ux, hux, rfl⟩ y ⟨uy, huy, rfl⟩
    simpa [← eval_revPoly] using hsi ux hux uy huy

private lemma cad_tower_aux :
    ∀ (m : ℕ) (M : Finset (MvPolynomial (Fin m) ℝ)),
      ∃ 𝒞 : ∀ k : ℕ, k ≤ m → Set (Set (Fin k → ℝ)),
        (∀ (k : ℕ) (hk : k ≤ m), IsSnocCAD k (𝒞 k hk)) ∧
        (∀ (k : ℕ) (hk : k + 1 ≤ m),
          Set.image Fin.init '' 𝒞 (k + 1) hk = 𝒞 k (Nat.le_of_succ_le hk)) ∧
        (∀ (k : ℕ) (hk : k ≤ m) (C : Set (Fin k → ℝ)), C ∈ 𝒞 k hk →
          IsPolySignInvariant (iteratedProjPolyAt k hk M) C)
  | 0, M => by
    refine ⟨fun k hk ↦ Nat.eq_zero_of_le_zero hk ▸ {Set.univ}, fun k hk ↦ ?_,
      fun k hk ↦ absurd hk (by omega), fun k hk C hC ↦ ?_⟩
    · cases Nat.eq_zero_of_le_zero hk
      rw [isSnocCAD_def]
      convert TauCeti.IsCAD.zero
      ext E; simp [Set.image_univ]
    · cases Nat.eq_zero_of_le_zero hk
      intro f _
      exact subsingleton_of_subsingleton.signInvariant
  | m + 1, M => by
    obtain ⟨𝒞₀, h𝒞₀_cad, h𝒞₀_init, h𝒞₀_inv⟩ := cad_tower_aux m (projPoly m M)
    obtain ⟨𝒞top, h𝒞top_cad, h𝒞top_init, h𝒞top_inv⟩ :=
      exists_snocCAD_lift M (h𝒞₀_cad m le_rfl) fun C hC ↦ by
        simpa using h𝒞₀_inv m le_rfl C hC
    let 𝒞 : ∀ k : ℕ, k ≤ m + 1 → Set (Set (Fin k → ℝ)) := fun k hk ↦
      if hkm : k = m + 1 then hkm ▸ 𝒞top
      else 𝒞₀ k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hk hkm))
    refine ⟨𝒞, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk C hC ↦ ?_⟩
    · by_cases hkm : k = m + 1
      · subst hkm; simpa [𝒞] using h𝒞top_cad
      · simpa [𝒞, hkm] using h𝒞₀_cad k _
    · by_cases hkm : k = m
      · subst hkm; simp [𝒞, h𝒞top_init]
      · have hk' : k + 1 ≤ m := by omega
        have hne1 : k + 1 ≠ m + 1 := by omega
        have hne2 : k ≠ m + 1 := by omega
        have h1 : 𝒞 (k + 1) hk = 𝒞₀ (k + 1) hk' := dite_eq_right hne1
        have h2 : 𝒞 k (Nat.le_of_succ_le hk) = 𝒞₀ k (Nat.le_of_succ_le hk') :=
          dite_eq_right hne2
        rw [h1, h2]; exact h𝒞₀_init k hk'
    · by_cases hkm : k = m + 1
      · subst hkm
        simp only [𝒞, ↓reduceDIte] at hC
        simpa using h𝒞top_inv C hC
      · have hkm' : k ≤ m := by omega
        simp only [𝒞, hkm, ↓reduceDIte] at hC
        rw [iteratedProjPolyAt_lt hkm']
        exact h𝒞₀_inv k hkm' C hC

/-- **Cylindrical Algebraic Decomposition**:
Given a finite family `L ⊆ ℝ[X_1, …, X_n]`, there exist finite partitions `𝒞 k` of `ℝ^k` into
connected semialgebraic cells for all `k ≤ n` satisfying:
1. Every cell `C ∈ 𝒞 1` is either a point or an open interval/ray;
2. For `k + 1 ≤ n` and `C ∈ 𝒞 k`, the graph and band cells determined by finitely many continuous
   semialgebraic root functions `ξ_0 < ⋯ < ξ_{r-1} : C → ℝ` are exactly
   `{E ∈ 𝒞(k+1) | Fin.init '' E = C}`;
3. Every cell is semialgebraically homeomorphic to an open cube `(0, 1)^d`;
4. Every cell `C ∈ 𝒞 k` is `L^{(n-k)}`-invariant (`iteratedProjPolyAt k hk L`). -/
theorem cad_theorem {n : ℕ} (L : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞 : ∀ k : ℕ, k ≤ n → Set (Set (Fin k → ℝ)),
      (∀ (k : ℕ) (hk : k ≤ n), IsSnocCAD k (𝒞 k hk)) ∧
      (∀ (h1 : 1 ≤ n), ∀ C ∈ 𝒞 1 h1, (∃ a : ℝ, C = {fun _ ↦ a}) ∨
        {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}.IsOpenIntervalOrRay) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ n) (C : Set (Fin k → ℝ)), C ∈ 𝒞 k (Nat.le_of_succ_le hk) →
        ∃ (r : ℕ) (ξ : Fin r → (Fin k → ℝ) → ℝ),
          (∀ i, ContinuousOn (ξ i) C) ∧
          (∀ i, TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ ξ i x) C) ∧
          (∀ x ∈ C, StrictMono fun i ↦ ξ i x) ∧
          {E ∈ 𝒞 (k + 1) hk | Fin.init '' E = C} = snocStackCells C ξ) ∧
      (∀ (k : ℕ) (hk : k ≤ n) (C : Set (Fin k → ℝ)), C ∈ 𝒞 k hk →
        ∃ (d : ℕ) (ψ : ↥C ≃ₜ ↥(openCube d)),
          d ≤ k ∧ TauCeti.semialgebraicDim C = (d : WithBot ℕ∞) ∧
          IsSemialgebraicHomeomorph ψ) ∧
      (∀ (k : ℕ) (hk : k ≤ n) (C : Set (Fin k → ℝ)), C ∈ 𝒞 k hk →
        IsPolySignInvariant (iteratedProjPolyAt k hk L) C) := by
  obtain ⟨𝒞, hcad, hinit, hinv⟩ := cad_tower_aux n L
  refine ⟨𝒞, hcad, fun h1 C hC ↦ (hcad 1 h1).isSnocCAD_fin_one_cell_spec hC, ?_, ?_, hinv⟩
  · intro k hk C hC
    have hC' : C ∈ Set.image Fin.init '' 𝒞 (k + 1) hk := by
      rw [hinit k hk]; exact hC
    exact (hcad (k + 1) hk).exists_snocStackCells hC'
  · intro k hk C hC
    exact (hcad k hk).exists_isSemialgebraicHomeomorph_openCube hC

end SnocCAD

end Papers.arxiv_2607_07180
