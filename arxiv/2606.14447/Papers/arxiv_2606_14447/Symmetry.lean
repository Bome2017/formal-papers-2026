module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14447.Augmentation
public import Papers.arxiv_2606_14447.CircuitSynthesis
public import Papers.arxiv_2606_14447.Sharpness
public import Papers.arxiv_2606_14447.VariationalMonotonicity

import Mathlib.Tactic.Ring

/-!
# Graph-Automorphism Symmetry Sectors and Non-Vacuity Witnesses

This module formalizes Theorem (Automorphism-sector invariance) from Appendix D of Mithilesh Kumar
and Yusuf Tahir, *"Dealing with locality in QAOA"* (`arXiv:2606.14447`, `main.tex:1480-1557`),
together with concrete non-degenerate joint-hypothesis witnesses confirming non-vacuity of the
headline theorems.

## Main definitions

* `permUnitary`: qubit-permutation unitary `P_g` induced by `g : Equiv.Perm V` (`main.tex:1483`).
* `fixedPointSubspace`: `Γ`-fixed subspace `ℋ^Γ = {ψ : ∀ g ∈ Γ, P_g ψ = ψ}` (`main.tex:1512`).
* `characterSector`: general 1-dimensional symmetry sector `{ψ : ∀ g ∈ Γ, P_g ψ = χ(g) ψ}` for a
  group character `χ : Γ →* ℂ`.

## Main results

* `permUnitary_mul`, `permUnitary_conjTranspose`, `permUnitary_mem_unitaryGroup`,
  `permUnitary_conj_siteOp`: representation properties of `g ↦ P_g`.
* `commute_permUnitary_maxCutHamiltonian`, `commute_permUnitary_xxMixerUnitary`,
  `commute_permUnitary_xxQAOAUnitary`, `automorphism_sector_invariance`:
  Theorem (Automorphism-sector invariance, `main.tex:1485-1557`).
* `nonvacuity_c4_automorphism_witness`, `nonvacuity_p4_augmentation_and_coloring_witness`:
  concrete non-degenerate joint-hypothesis witnesses on `Fin 4`.
-/

public section

noncomputable section

open Complex Finset Matrix NormedSpace SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2606_14447

section PermUnitaryBasic

variable {V : Type*} [Fintype V]

/-- Qubit-permutation unitary `P_g` induced by a vertex permutation `g : Equiv.Perm V`
(`main.tex:1483`): `(P_g) σ τ = 1` iff `τ = σ ∘ g`, so `P_g |τ⟩ = |τ ∘ g⁻¹⟩` moves qubit `i` to
site `g i`. -/
def permUnitary (g : Equiv.Perm V) : QubitOp V :=
  Matrix.of fun σ τ ↦ if τ = σ ∘ g then 1 else 0

/-- Entrywise evaluation of `permUnitary g`. -/
theorem permUnitary_apply (g : Equiv.Perm V) (σ τ : V → Bool) :
    permUnitary g σ τ = if τ = σ ∘ g then 1 else 0 := by rfl

/-- `permUnitary 1 = 1`. -/
@[simp]
theorem permUnitary_one : permUnitary (1 : Equiv.Perm V) = 1 := by
  ext σ τ
  rw [permUnitary_apply, Matrix.one_apply]
  have heq : (τ = σ ∘ (1 : Equiv.Perm V)) ↔ σ = τ := by
    simp [eq_comm]
  exact if_congr heq rfl rfl

/-- Adjoint identity `P_g† = P_{g⁻¹}`. -/
theorem permUnitary_conjTranspose (g : Equiv.Perm V) :
    (permUnitary g)ᴴ = permUnitary g⁻¹ := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, permUnitary_apply, permUnitary_apply]
  have hiff : σ = τ ∘ ⇑g ↔ τ = σ ∘ ⇑g⁻¹ := by
    constructor <;> intro h <;> ext v
    · have := congrFun h (g⁻¹ v)
      simpa using this.symm
    · have := congrFun h (g v)
      simpa using this.symm
  by_cases h1 : σ = τ ∘ ⇑g
  · have h2 : τ = σ ∘ ⇑g⁻¹ := hiff.1 h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte, star_one]
  · have h2 : τ ≠ σ ∘ ⇑g⁻¹ := fun h ↦ h1 (hiff.2 h)
    simp only [eq_false h1, eq_false h2, ↓reduceIte, star_zero]

end PermUnitaryBasic

section AutomorphismSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Homomorphism property `P_g * P_h = P_{g * h}`. -/
theorem permUnitary_mul (g h : Equiv.Perm V) :
    permUnitary g * permUnitary h = permUnitary (g * h) := by
  ext σ τ
  rw [Matrix.mul_apply, permUnitary_apply]
  rw [Finset.sum_eq_single (σ ∘ g)]
  · rw [permUnitary_apply, permUnitary_apply]
    simp only [↓reduceIte, one_mul]
    have hcomp : (σ ∘ g) ∘ h = σ ∘ (g * h) := rfl
    rw [hcomp]
  · intro ρ _ hne
    rw [permUnitary_apply]
    simp [hne]
  · simp

/-- `permUnitary g` is unitary. -/
theorem permUnitary_mem_unitaryGroup (g : Equiv.Perm V) :
    permUnitary g ∈ unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change permUnitary g * (permUnitary g)ᴴ = 1
  rw [permUnitary_conjTranspose, permUnitary_mul, mul_inv_cancel, permUnitary_one]

/-- Entrywise conjugation formula `(P_g * A * P_g†) σ τ = A (σ ∘ g) (τ ∘ g)`. -/
theorem permUnitary_conj_apply (g : Equiv.Perm V) (A : QubitOp V) (σ τ : V → Bool) :
    (permUnitary g * A * (permUnitary g)ᴴ) σ τ = A (σ ∘ g) (τ ∘ g) := by
  rw [permUnitary_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ ⇑g)]
  · rw [permUnitary_apply g⁻¹ (τ ∘ ⇑g) τ]
    have hcomp : τ = (τ ∘ ⇑g) ∘ ⇑g⁻¹ := by ext v; simp
    simp only [eq_true hcomp, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ ∘ ⇑g)]
    · rw [permUnitary_apply]
      simp
    · intro ρ _ hne
      rw [permUnitary_apply]
      simp [hne]
    · simp
  · intro ρ _ hne
    rw [permUnitary_apply]
    have hnot : τ ≠ ρ ∘ ⇑g⁻¹ := by
      intro h
      apply hne
      ext v
      have := congrFun h (g v)
      simpa using this.symm
    simp only [eq_false hnot, ↓reduceIte, mul_zero]
  · simp

/-- `P_g` conjugates any single-site operator at `v` to site `g v`. -/
theorem permUnitary_conj_siteOp (g : Equiv.Perm V) (v : V) (M : Matrix Bool Bool ℂ) :
    permUnitary g * siteOp v M * (permUnitary g)ᴴ = siteOp (g v) M := by
  ext σ τ
  rw [permUnitary_conj_apply, siteOp_apply, siteOp_apply]
  have hcond : (∀ w ≠ v, (σ ∘ g) w = (τ ∘ g) w) ↔ (∀ u ≠ g v, σ u = τ u) := by
    constructor
    · intro h u hu
      have hne : g⁻¹ u ≠ v := fun heq ↦ hu (by simp [← heq])
      simpa using h (g⁻¹ u) hne
    · intro h w hw
      exact h (g w) fun heq ↦ hw (g.injective heq)
  exact if_congr hcond rfl rfl

/-- `P_g X_v P_g† = X_{g v}`. -/
theorem permUnitary_conj_pauliXAt (g : Equiv.Perm V) (v : V) :
    permUnitary g * pauliXAt v * (permUnitary g)ᴴ = pauliXAt (g v) := by
  rw [pauliXAt_eq_siteOp, pauliXAt_eq_siteOp, permUnitary_conj_siteOp]

/-- `P_g Z_v P_g† = Z_{g v}`. -/
theorem permUnitary_conj_pauliZAt (g : Equiv.Perm V) (v : V) :
    permUnitary g * pauliZAt v * (permUnitary g)ᴴ = pauliZAt (g v) := by
  rw [pauliZAt_eq_siteOp, pauliZAt_eq_siteOp, permUnitary_conj_siteOp]

/-- `P_g C_{uv} P_g† = C_{g(u), g(v)}`. -/
theorem permUnitary_conj_edgeCost (g : Equiv.Perm V) (u v : V) :
    permUnitary g * edgeCost u v * (permUnitary g)ᴴ = edgeCost (g u) (g v) := by
  have hL : (permUnitary g)ᴴ * permUnitary g = 1 :=
    (Matrix.mem_unitaryGroup_iff').1 (permUnitary_mem_unitaryGroup g)
  have hR : permUnitary g * (permUnitary g)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).1 (permUnitary_mem_unitaryGroup g)
  rw [edgeCost_eq, edgeCost_eq, pauliZZ_eq, pauliZZ_eq, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, Matrix.mul_one, hR]
  congr 2
  calc
    permUnitary g * (pauliZAt u * pauliZAt v) * (permUnitary g)ᴴ
      = permUnitary g * pauliZAt u * ((permUnitary g)ᴴ * permUnitary g) *
          pauliZAt v * (permUnitary g)ᴴ := by
          rw [hL]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (permUnitary g * pauliZAt u * (permUnitary g)ᴴ) *
          (permUnitary g * pauliZAt v * (permUnitary g)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = pauliZAt (g u) * pauliZAt (g v) := by
          rw [permUnitary_conj_pauliZAt, permUnitary_conj_pauliZAt]

/-- `P_g sym2EdgeCost(e) P_g† = sym2EdgeCost(g(e))`. -/
theorem permUnitary_conj_sym2EdgeCost (g : Equiv.Perm V) (e : Sym2 V) :
    permUnitary g * sym2EdgeCost e * (permUnitary g)ᴴ = sym2EdgeCost (e.map g) := by
  induction e using Sym2.ind with
  | _ u v =>
    change permUnitary g * sym2EdgeCost s(u, v) * (permUnitary g)ᴴ = sym2EdgeCost s(g u, g v)
    rw [sym2EdgeCost_mk, sym2EdgeCost_mk, permUnitary_conj_edgeCost]

/-- `P_g sym2PauliXX(e) P_g† = sym2PauliXX(g(e))`. -/
theorem permUnitary_conj_sym2PauliXX (g : Equiv.Perm V) (e : Sym2 V) :
    permUnitary g * sym2PauliXX e * (permUnitary g)ᴴ = sym2PauliXX (e.map g) := by
  have hL : (permUnitary g)ᴴ * permUnitary g = 1 :=
    (Matrix.mem_unitaryGroup_iff').1 (permUnitary_mem_unitaryGroup g)
  induction e using Sym2.ind with
  | _ u v =>
    change permUnitary g * sym2PauliXX s(u, v) * (permUnitary g)ᴴ = sym2PauliXX s(g u, g v)
    rw [sym2PauliXX_mk, sym2PauliXX_mk, pauliXX_eq, pauliXX_eq]
    calc
      permUnitary g * (pauliXAt u * pauliXAt v) * (permUnitary g)ᴴ
        = permUnitary g * pauliXAt u * ((permUnitary g)ᴴ * permUnitary g) *
            pauliXAt v * (permUnitary g)ᴴ := by
            rw [hL]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (permUnitary g * pauliXAt u * (permUnitary g)ᴴ) *
            (permUnitary g * pauliXAt v * (permUnitary g)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = pauliXAt (g u) * pauliXAt (g v) := by
            rw [permUnitary_conj_pauliXAt, permUnitary_conj_pauliXAt]

/-- An automorphism `g` of `H` fixes `graphEdgeFinset H` under `Sym2.map g`. -/
private theorem image_sym2Map_graphEdgeFinset {H : SimpleGraph V} {g : Equiv.Perm V}
    (hg : ∀ u v, H.Adj (g u) (g v) ↔ H.Adj u v) :
    (graphEdgeFinset H).image (Sym2.map g) = graphEdgeFinset H := by
  ext e
  simp only [Finset.mem_image, mem_graphEdgeFinset]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v => exact (hg u v).2 he'
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨s(g⁻¹ u, g⁻¹ v), ?_, ?_⟩
      · exact (hg (g⁻¹ u) (g⁻¹ v)).1 (by simpa using he)
      · change s(g (g⁻¹ u), g (g⁻¹ v)) = s(u, v)
        simp

/-- If `g` preserves `G`, then `P_g C P_g† = C` and `[P_g, C] = 0` (`main.tex:1500, 1530`). -/
theorem commute_permUnitary_maxCutHamiltonian {G : SimpleGraph V} {g : Equiv.Perm V}
    (hg : ∀ u v, G.Adj (g u) (g v) ↔ G.Adj u v) :
    Commute (permUnitary g) (maxCutHamiltonian G) := by
  have hconj : permUnitary g * maxCutHamiltonian G * (permUnitary g)ᴴ = maxCutHamiltonian G := by
    rw [maxCutHamiltonian_eq, Finset.mul_sum, Finset.sum_mul]
    have hterm : ∑ e ∈ graphEdgeFinset G, permUnitary g * sym2EdgeCost e * (permUnitary g)ᴴ =
        ∑ e ∈ graphEdgeFinset G, sym2EdgeCost (e.map g) :=
      Finset.sum_congr rfl fun e _ ↦ permUnitary_conj_sym2EdgeCost g e
    rw [hterm, ← Finset.sum_image (f := sym2EdgeCost) (g := Sym2.map g)
      (fun _ _ _ _ heq ↦ Sym2.map.injective g.injective heq),
      image_sym2Map_graphEdgeFinset hg]
  have hL : (permUnitary g)ᴴ * permUnitary g = 1 :=
    (Matrix.mem_unitaryGroup_iff').1 (permUnitary_mem_unitaryGroup g)
  change permUnitary g * maxCutHamiltonian G = maxCutHamiltonian G * permUnitary g
  calc
    permUnitary g * maxCutHamiltonian G
      = permUnitary g * maxCutHamiltonian G * ((permUnitary g)ᴴ * permUnitary g) := by
          rw [hL, Matrix.mul_one]
    _ = (permUnitary g * maxCutHamiltonian G * (permUnitary g)ᴴ) * permUnitary g := by
          simp only [Matrix.mul_assoc]
    _ = maxCutHamiltonian G * permUnitary g := by rw [hconj]

/-- If `g` preserves `G`, then `[P_g, U(C, γ)] = 0`. -/
theorem commute_permUnitary_costUnitary {G : SimpleGraph V} {g : Equiv.Perm V}
    (hg : ∀ u v, G.Adj (g u) (g v) ↔ G.Adj u v) (γ : ℝ) :
    Commute (permUnitary g) (costUnitary G γ) := by
  rw [costUnitary_eq]
  exact ((commute_permUnitary_maxCutHamiltonian hg).smul_right _).exp_right

/-- Every permutation unitary commutes with the standard mixer Hamiltonian `∑_v X_v`. -/
theorem commute_permUnitary_standardMixerHamiltonian (g : Equiv.Perm V) :
    Commute (permUnitary g) (standardMixerHamiltonian V) := by
  have hconj :
      permUnitary g * standardMixerHamiltonian V * (permUnitary g)ᴴ =
        standardMixerHamiltonian V := by
    rw [standardMixerHamiltonian_eq, Finset.mul_sum, Finset.sum_mul]
    have hterm : ∑ v : V, permUnitary g * pauliXAt v * (permUnitary g)ᴴ =
        ∑ v : V, pauliXAt (g v) :=
      Finset.sum_congr rfl fun v _ ↦ permUnitary_conj_pauliXAt g v
    rw [hterm]
    exact Fintype.sum_equiv g (fun v ↦ pauliXAt (g v)) (fun v ↦ pauliXAt v) (fun _ ↦ rfl)
  have hL : (permUnitary g)ᴴ * permUnitary g = 1 :=
    (Matrix.mem_unitaryGroup_iff').1 (permUnitary_mem_unitaryGroup g)
  change permUnitary g * standardMixerHamiltonian V = standardMixerHamiltonian V * permUnitary g
  calc
    permUnitary g * standardMixerHamiltonian V
      = permUnitary g * standardMixerHamiltonian V * ((permUnitary g)ᴴ * permUnitary g) := by
          rw [hL, Matrix.mul_one]
    _ = (permUnitary g * standardMixerHamiltonian V * (permUnitary g)ᴴ) * permUnitary g := by
          simp only [Matrix.mul_assoc]
    _ = standardMixerHamiltonian V * permUnitary g := by rw [hconj]

/-- If `g` preserves `G_M` and `β` is constant on `g`-orbits of mixer edges, then
`[P_g, H_B(β)] = 0` (`main.tex:1548-1550`). -/
theorem commute_permUnitary_xxMixerHamiltonian {G_M : SimpleGraph V} {g : Equiv.Perm V}
    (hg : ∀ u v, G_M.Adj (g u) (g v) ↔ G_M.Adj u v) {β : XXMixerParams V}
    (hβ : ∀ e ∈ G_M.edgeSet, β.edgeAngle (e.map g) = β.edgeAngle e) :
    Commute (permUnitary g) (xxMixerHamiltonian G_M β) := by
  have hconj :
      permUnitary g * xxMixerHamiltonian G_M β * (permUnitary g)ᴴ =
        xxMixerHamiltonian G_M β := by
    rw [xxMixerHamiltonian_eq, mul_add, add_mul]
    congr 1
    · have hR : permUnitary g * (permUnitary g)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).1 (permUnitary_mem_unitaryGroup g)
      rw [mul_smul_comm, smul_mul_assoc, (commute_permUnitary_standardMixerHamiltonian g).eq,
        Matrix.mul_assoc, hR, Matrix.mul_one]
    · rw [Finset.mul_sum, Finset.sum_mul]
      have hterm :
          ∑ e ∈ graphEdgeFinset G_M,
              permUnitary g * ((β.edgeAngle e : ℂ) • sym2PauliXX e) * (permUnitary g)ᴴ =
            ∑ e ∈ graphEdgeFinset G_M,
              (β.edgeAngle (e.map g) : ℂ) • sym2PauliXX (e.map g) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, permUnitary_conj_sym2PauliXX,
          hβ e (mem_graphEdgeFinset.1 he)]
      rw [hterm, ← Finset.sum_image (f := fun e ↦ (β.edgeAngle e : ℂ) • sym2PauliXX e)
        (g := Sym2.map g) (fun _ _ _ _ heq ↦ Sym2.map.injective g.injective heq),
        image_sym2Map_graphEdgeFinset hg]
  have hL : (permUnitary g)ᴴ * permUnitary g = 1 :=
    (Matrix.mem_unitaryGroup_iff').1 (permUnitary_mem_unitaryGroup g)
  change permUnitary g * xxMixerHamiltonian G_M β = xxMixerHamiltonian G_M β * permUnitary g
  calc
    permUnitary g * xxMixerHamiltonian G_M β
      = permUnitary g * xxMixerHamiltonian G_M β * ((permUnitary g)ᴴ * permUnitary g) := by
          rw [hL, Matrix.mul_one]
    _ = (permUnitary g * xxMixerHamiltonian G_M β * (permUnitary g)ᴴ) * permUnitary g := by
          simp only [Matrix.mul_assoc]
    _ = xxMixerHamiltonian G_M β * permUnitary g := by rw [hconj]

/-- If `g` preserves `G_M` and `β` is orbit-constant, then `[P_g, U_B(β)] = 0` (`main.tex:1502`). -/
theorem commute_permUnitary_xxMixerUnitary {G_M : SimpleGraph V} {g : Equiv.Perm V}
    (hg : ∀ u v, G_M.Adj (g u) (g v) ↔ G_M.Adj u v) {β : XXMixerParams V}
    (hβ : ∀ e ∈ G_M.edgeSet, β.edgeAngle (e.map g) = β.edgeAngle e) :
    Commute (permUnitary g) (xxMixerUnitary G_M β) := by
  rw [xxMixerUnitary_eq]
  exact ((commute_permUnitary_xxMixerHamiltonian hg hβ).smul_right _).exp_right

/-- Full depth-`p` unitary commutation `[P_g, U_p] = 0` (`main.tex:1506`). -/
theorem commute_permUnitary_xxQAOAUnitary {G G_M : SimpleGraph V} {g : Equiv.Perm V}
    (hG : ∀ u v, G.Adj (g u) (g v) ↔ G.Adj u v)
    (hGM : ∀ u v, G_M.Adj (g u) (g v) ↔ G_M.Adj u v)
    (p : ℕ) (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V)
    (hβ : ∀ l : Fin p, ∀ e ∈ G_M.edgeSet, (β l).edgeAngle (e.map g) = (β l).edgeAngle e) :
    Commute (permUnitary g) (xxQAOAUnitary G G_M p γ β) := by
  induction p with
  | zero =>
    rw [xxQAOAUnitary_zero]
    exact Commute.one_right _
  | succ k ih =>
    rw [xxQAOAUnitary_succ]
    exact ((commute_permUnitary_xxMixerUnitary hGM (hβ (Fin.last k))).mul_right
      (commute_permUnitary_costUnitary hG (γ (Fin.last k)))).mul_right
      (ih (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc) (fun i ↦ hβ i.castSucc))

/-- The `Γ`-fixed-point subspace `ℋ^Γ = {ψ : ∀ g ∈ Γ, P_g ψ = ψ}` (`main.tex:1512-1518`). -/
def fixedPointSubspace (Γ : Subgroup (Equiv.Perm V)) : Submodule ℂ (QubitSpace V) where
  carrier := { ψ | ∀ g ∈ Γ, WithLp.toLp 2 (permUnitary g *ᵥ ψ.ofLp) = ψ }
  zero_mem' := fun g _ ↦ by
    apply WithLp.ofLp_injective 2
    simp
  add_mem' := fun {x y} hx hy g hg ↦ by
    have h1 := congrArg WithLp.ofLp (hx g hg)
    have h2 := congrArg WithLp.ofLp (hy g hg)
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_add, Matrix.mulVec_add] at h1 h2 ⊢
    rw [h1, h2]
  smul_mem' := fun c {x} hx g hg ↦ by
    have h1 := congrArg WithLp.ofLp (hx g hg)
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul] at h1 ⊢
    rw [h1]

/-- The `χ`-isotypic symmetry sector `{ψ : ∀ g ∈ Γ, P_g ψ = χ(g) ψ}` for a group character
`χ : Γ →* ℂ` (`main.tex:1510`). -/
def characterSector (Γ : Subgroup (Equiv.Perm V)) (χ : Γ →* ℂ) : Submodule ℂ (QubitSpace V) where
  carrier := { ψ | ∀ g : Γ, WithLp.toLp 2 (permUnitary g.1 *ᵥ ψ.ofLp) = χ g • ψ }
  zero_mem' := fun g ↦ by
    apply WithLp.ofLp_injective 2
    simp
  add_mem' := fun {x y} hx hy g ↦ by
    have h1 := congrArg WithLp.ofLp (hx g)
    have h2 := congrArg WithLp.ofLp (hy g)
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, smul_add] at h1 h2 ⊢
    rw [h1, h2]
  smul_mem' := fun c {x} hx g ↦ by
    have h1 := congrArg WithLp.ofLp (hx g)
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul] at h1 ⊢
    rw [h1, smul_comm]

/-- Membership in `fixedPointSubspace Γ`. -/
theorem mem_fixedPointSubspace {Γ : Subgroup (Equiv.Perm V)} {ψ : QubitSpace V} :
    ψ ∈ fixedPointSubspace Γ ↔ ∀ g ∈ Γ, WithLp.toLp 2 (permUnitary g *ᵥ ψ.ofLp) = ψ := by rfl

/-- Membership in `characterSector Γ χ`. -/
theorem mem_characterSector {Γ : Subgroup (Equiv.Perm V)} {χ : Γ →* ℂ} {ψ : QubitSpace V} :
    ψ ∈ characterSector Γ χ ↔ ∀ g : Γ, WithLp.toLp 2 (permUnitary g.1 *ᵥ ψ.ofLp) = χ g • ψ := by
  rfl

/-- The uniform initial state `|+⟩^{⊗ V}` is `Γ`-invariant for every subgroup `Γ ≤ Perm V`. -/
theorem uniformState_mem_fixedPointSubspace (Γ : Subgroup (Equiv.Perm V)) :
    uniformState V ∈ fixedPointSubspace Γ := by
  rw [mem_fixedPointSubspace]
  intro g _
  apply WithLp.ofLp_injective 2
  ext σ
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ ∘ g)]
  · rw [permUnitary_apply]
    simp only [↓reduceIte, one_mul, uniformState_eq_productState, productState_ofLp]
    exact Fintype.prod_equiv g (fun v ↦ plusKet.ofLp (σ (g v))) (fun v ↦ plusKet.ofLp (σ v))
      (fun _ ↦ rfl)
  · intro τ _ hne
    rw [permUnitary_apply]
    simp [hne]
  · simp

/-- **Theorem (Automorphism-sector invariance)** (`main.tex:1485-1557`):
if every `g ∈ Γ` is an automorphism of both `G` and `G_M` and the mixer parameters are constant on
`Γ`-orbits of transport edges at each layer, then:
1. `[P_g, C] = 0`, `[P_g, U_B(β^{(ℓ)})] = 0`, and `[P_g, U_p] = 0` for all `g ∈ Γ` and all `ℓ`.
2. Every character symmetry sector `characterSector Γ χ` is invariant under `U_p`.
3. The fixed-point subspace `ℋ^Γ` is invariant under `U_p`; in particular, the QAOA state
   `U_p |+⟩^{⊗ V}` remains in `ℋ^Γ`. -/
theorem automorphism_sector_invariance {G G_M : SimpleGraph V} (Γ : Subgroup (Equiv.Perm V))
    (hG : ∀ g ∈ Γ, ∀ u v, G.Adj (g u) (g v) ↔ G.Adj u v)
    (hGM : ∀ g ∈ Γ, ∀ u v, G_M.Adj (g u) (g v) ↔ G_M.Adj u v)
    (p : ℕ) (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V)
    (hβ : ∀ g ∈ Γ, ∀ l : Fin p, ∀ e ∈ G_M.edgeSet,
      (β l).edgeAngle (e.map g) = (β l).edgeAngle e) :
    let U := xxQAOAUnitary G G_M p γ β
    (∀ g ∈ Γ, commutator (permUnitary g) (maxCutHamiltonian G) = 0) ∧
    (∀ g ∈ Γ, ∀ l : Fin p, commutator (permUnitary g) (xxMixerUnitary G_M (β l)) = 0) ∧
    (∀ g ∈ Γ, commutator (permUnitary g) U = 0) ∧
    (∀ (χ : Γ →* ℂ) (ψ : QubitSpace V), ψ ∈ characterSector Γ χ →
      WithLp.toLp 2 (U *ᵥ ψ.ofLp) ∈ characterSector Γ χ) ∧
    (∀ ψ : QubitSpace V, ψ ∈ fixedPointSubspace Γ →
      WithLp.toLp 2 (U *ᵥ ψ.ofLp) ∈ fixedPointSubspace Γ) ∧
    (xxQAOAState G G_M p γ β ∈ fixedPointSubspace Γ) := by
  intro U
  have hC : ∀ g ∈ Γ, commutator (permUnitary g) (maxCutHamiltonian G) = 0 := fun g hg ↦
    commutator_eq_zero_iff.2 (commute_permUnitary_maxCutHamiltonian (hG g hg))
  have hB : ∀ g ∈ Γ, ∀ l : Fin p, commutator (permUnitary g) (xxMixerUnitary G_M (β l)) = 0 :=
    fun g hg l ↦ commutator_eq_zero_iff.2
      (commute_permUnitary_xxMixerUnitary (hGM g hg) (hβ g hg l))
  have hU_comm : ∀ g ∈ Γ, Commute (permUnitary g) U := fun g hg ↦
    commute_permUnitary_xxQAOAUnitary (hG g hg) (hGM g hg) p γ β (hβ g hg)
  have hU : ∀ g ∈ Γ, commutator (permUnitary g) U = 0 := fun g hg ↦
    commutator_eq_zero_iff.2 (hU_comm g hg)
  have hchar : ∀ (χ : Γ →* ℂ) (ψ : QubitSpace V), ψ ∈ characterSector Γ χ →
      WithLp.toLp 2 (U *ᵥ ψ.ofLp) ∈ characterSector Γ χ := by
    intro χ ψ hψ
    rw [mem_characterSector] at hψ ⊢
    intro g
    have hψg := congrArg WithLp.ofLp (hψ g)
    simp only [WithLp.ofLp_smul] at hψg
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul]
    rw [Matrix.mulVec_mulVec, (hU_comm g.1 g.2).eq, ← Matrix.mulVec_mulVec, hψg,
      Matrix.mulVec_smul]
  have hfix : ∀ ψ : QubitSpace V, ψ ∈ fixedPointSubspace Γ →
      WithLp.toLp 2 (U *ᵥ ψ.ofLp) ∈ fixedPointSubspace Γ := by
    intro ψ hψ
    rw [mem_fixedPointSubspace] at hψ ⊢
    intro g hg
    have hψg : permUnitary g *ᵥ ψ.ofLp = ψ.ofLp := congrArg WithLp.ofLp (hψ g hg)
    apply WithLp.ofLp_injective 2
    change permUnitary g *ᵥ (U *ᵥ ψ.ofLp) = U *ᵥ ψ.ofLp
    rw [Matrix.mulVec_mulVec, (hU_comm g hg).eq, ← Matrix.mulVec_mulVec, hψg]
  have hstate : xxQAOAState G G_M p γ β ∈ fixedPointSubspace Γ := by
    rw [xxQAOAState_eq]
    exact hfix (uniformState V) (uniformState_mem_fixedPointSubspace Γ)
  exact ⟨hC, hB, hU, hchar, hfix, hstate⟩

end AutomorphismSymmetry

section NonVacuityWitnesses

/-- Concrete non-degenerate joint-hypothesis witness for `automorphism_sector_invariance` on the
4-cycle `C_4` (`V = Fin 4`) augmented by the diagonal transport edge `{0, 2}` under the reflection
automorphism swapping `1 ↔ 3` (generating a nontrivial subgroup `Γ ≅ ℤ/2ℤ`). -/
theorem nonvacuity_c4_automorphism_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
    let G_M : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b ↦ a = 0 ∧ b = 2
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    let Γ : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.closure {σ}
    let β : Fin 1 → XXMixerParams (Fin 4) := fun _ ↦ ⟨Real.pi / 4, fun _ ↦ Real.pi / 8⟩
    σ ≠ 1 ∧
      (∀ g ∈ Γ, ∀ u v, G.Adj (g u) (g v) ↔ G.Adj u v) ∧
      (∀ g ∈ Γ, ∀ u v, G_M.Adj (g u) (g v) ↔ G_M.Adj u v) ∧
      (∀ g ∈ Γ, ∀ l : Fin 1, ∀ e ∈ G_M.edgeSet, (β l).edgeAngle (e.map g) = (β l).edgeAngle e) ∧
      xxQAOAState G G_M 1 (fun _ ↦ Real.pi / 2) β ∈ fixedPointSubspace Γ := by
  intro G G_M σ Γ β
  have hσ_ne : σ ≠ 1 := by
    intro h
    have := congrArg (fun f : Equiv.Perm (Fin 4) ↦ f 1) h
    simp [σ] at this
  have hG_σ : ∀ u v : Fin 4, G.Adj (σ u) (σ v) ↔ G.Adj u v := by
    decide
  have hGM_σ : ∀ u v : Fin 4, G_M.Adj (σ u) (σ v) ↔ G_M.Adj u v := by
    decide
  have hG : ∀ g ∈ Γ, ∀ u v : Fin 4, G.Adj (g u) (g v) ↔ G.Adj u v := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ u v : Fin 4, G.Adj (g u) (g v) ↔ G.Adj u v)
      (fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hG_σ)
      (fun u v ↦ Iff.rfl)
      (fun x y _ _ hx hy u v ↦ by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        exact (hx (y u) (y v)).trans (hy u v))
      (fun x _ hx u v ↦ by
        have h := hx (x⁻¹ u) (x⁻¹ v)
        simpa using h.symm) hg
  have hGM : ∀ g ∈ Γ, ∀ u v : Fin 4, G_M.Adj (g u) (g v) ↔ G_M.Adj u v := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ u v : Fin 4, G_M.Adj (g u) (g v) ↔ G_M.Adj u v)
      (fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hGM_σ)
      (fun u v ↦ Iff.rfl)
      (fun x y _ _ hx hy u v ↦ by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        exact (hx (y u) (y v)).trans (hy u v))
      (fun x _ hx u v ↦ by
        have h := hx (x⁻¹ u) (x⁻¹ v)
        simpa using h.symm) hg
  have hβ : ∀ g ∈ Γ, ∀ l : Fin 1, ∀ e ∈ G_M.edgeSet,
      (β l).edgeAngle (e.map g) = (β l).edgeAngle e := fun _ _ _ _ _ ↦ rfl
  have hinv := automorphism_sector_invariance Γ hG hGM 1 (fun _ ↦ Real.pi / 2) β hβ
  exact ⟨hσ_ne, hG, hGM, hβ, hinv.2.2.2.2.2⟩

/-- Concrete non-degenerate joint-hypothesis witness for `optimal_augmentation_depth_p_locality`,
`root_centered_augmentation_bound`, and `scheduled_xy_support_bound` on the path `P_4` (`Fin 4`):
`P_4` has diameter `3 > 2`, admits a nontrivial proper `2`-edge coloring, and has a nonempty
optimal diameter-`2` augmentation with `α_2(P_4) = 1`. -/
theorem nonvacuity_p4_augmentation_and_coloring_witness :
    let G : SimpleGraph (Fin 4) := sharpnessCostGraph 1 ⊔ sharpnessMixerGraph 1
    (2 : ℕ∞) < G.ediam ∧
      (∃ F_star, IsOptimalAugmentation G 2 F_star ∧ (graphEdgeFinset F_star).card = 1) ∧
      Nonempty (G.EdgeColoring (Fin 2)) := by
  intro G
  have h03 : G.edist (0 : Fin 4) 3 = 3 := by
    simpa [G] using sharpness_interaction_edist 1 0 3
  have hdiam_gt : (2 : ℕ∞) < G.ediam := by
    have hle : G.edist (0 : Fin 4) 3 ≤ G.ediam := SimpleGraph.edist_le_ediam
    rw [h03] at hle
    exact lt_of_lt_of_le (by norm_num : (2 : ℕ∞) < 3) hle
  -- Root-centered augmentation at `r = 1` adds the single shortcut edge `{1, 3}`
  -- (since `edist 1 3 = 2 > 1`).
  have hF1_mem : rootCenteredAugmentation G 1 1 ∈ feasibleAugmentations G 2 :=
    rootCenteredAugmentation_mem_feasible G (le_refl 1) 1
  have hball1 : graphBall G 1 1 = {0, 1, 2} := by
    ext v
    simp only [mem_graphBall, Finset.mem_insert, Finset.mem_singleton]
    have hd : G.edist 1 v = ((Int.natAbs ((1 : ℤ) - (v.1 : ℤ)) : ℕ) : ℕ∞) :=
      sharpness_interaction_edist 1 1 v
    rw [SimpleGraph.edist_comm, hd]
    fin_cases v <;> simp
  have hF1_card : (graphEdgeFinset (rootCenteredAugmentation G 1 1)).card = 1 := by
    rw [card_graphEdgeFinset_rootCenteredAugmentation, hball1]
    decide
  have hα_le : diamReductionNum G 2 ≤ 1 := hF1_card ▸ diamReductionNum_le_of_mem hF1_mem
  have hα_pos : 1 ≤ diamReductionNum G 2 := by
    obtain ⟨F_opt, hF_opt⟩ := exists_isOptimalAugmentation G (by decide : 1 ≤ 2)
    rw [isOptimalAugmentation_iff] at hF_opt
    rcases hF_opt with ⟨hF_opt_mem, hF_opt_card⟩
    by_contra h0
    have hzero : (graphEdgeFinset F_opt).card = 0 := by omega
    have hbot : F_opt = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(u, v) ∈ graphEdgeFinset F_opt := mem_graphEdgeFinset.2 hadj
      have hpos : 0 < (graphEdgeFinset F_opt).card := Finset.card_pos.2 ⟨s(u, v), hmem⟩
      omega
    have hle2 : G.ediam ≤ (2 : ℕ∞) := by
      have := (mem_feasibleAugmentations.1 hF_opt_mem).2
      rwa [hbot, sup_bot_eq] at this
    exact not_le_of_gt hdiam_gt hle2
  have hα_eq : diamReductionNum G 2 = 1 := le_antisymm hα_le hα_pos
  have hopt : IsOptimalAugmentation G 2 (rootCenteredAugmentation G 1 1) :=
    isOptimalAugmentation_iff.2 ⟨hF1_mem, hF1_card.trans hα_eq.symm⟩
  -- Proper `2`-edge coloring of `P_4`: color `{0,1}` and `{2,3}` with `0`, `{1,2}` with `1`.
  have hedge_cases : ∀ e ∈ G.edgeSet,
      e = s((0 : Fin 4), 1) ∨ e = s((1 : Fin 4), 2) ∨ e = s((2 : Fin 4), 3) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj := (sharpness_interaction_adj 1 a b).1 he
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  let col : G.EdgeColoring (Fin 2) :=
    SimpleGraph.EdgeColoring.mk
      (fun e ↦ if e.1 = s((1 : Fin 4), 2) then 1 else 0)
      (by
        rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ x hne hx₁ hx₂ heq
        have hne' : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext h)
        rcases hedge_cases e₁ he₁ with rfl | rfl | rfl <;>
          rcases hedge_cases e₂ he₂ with rfl | rfl | rfl
        · exact hne' rfl
        · simp at heq
        · simp only [Sym2.mem_iff] at hx₁ hx₂
          fin_cases x <;> simp at hx₁ hx₂
        · simp at heq
        · exact hne' rfl
        · simp at heq
        · simp only [Sym2.mem_iff] at hx₁ hx₂
          fin_cases x <;> simp at hx₁ hx₂
        · simp at heq
        · exact hne' rfl)
  exact ⟨hdiam_gt, ⟨rootCenteredAugmentation G 1 1, hopt, hF1_card⟩, ⟨col⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_14447
