module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy M. Dover, "Nests and nest
   accessories", arXiv:2610.05514, https://arxiv.org/abs/2610.05514. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.OppositeRegulus
public import PaperLib.Geometry.Incidence.CircleGeometry.MiquelianPlane
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Bruck's Correspondence Between Regular Spreads of $\mathrm{PG}(3, q)$ and $M(q)$

Formalization of Section 2 (Bruck's isomorphism between a regular spread of $\mathrm{PG}(3, q)$ and
the Miquelian inversive plane $M(q)$, unit circle regulus and opposite regulus, and the Bruck
kernel map $\Psi$) from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main definitions and results

* `Papers.arxiv_2610_05514.jLine`: the spread lines $\mathbf{J}(\infty) = \{(0, x) : x \in K\}$
  and $\mathbf{J}(k) = \{(x, k x) : x \in K\}$ ($k \in K$) in $V = K \times K$ viewed over
  $F = \mathrm{miquelianSubfield}\,\sigma$.
* `Papers.arxiv_2610_05514.desarguesianSpread`, `isSpread_desarguesianSpread`,
  `isRegularSpread_desarguesianSpread`: $\mathcal{S} = \{\mathbf{J}(k) : k \in K \cup \{\infty\}\}$
  is a regular $1$-spread of $\mathrm{PG}(3, q)$.
* `Papers.arxiv_2610_05514.upsilonEquiv`, `jLine_image_isRegulus_iff`,
  `regulusCircleEquiv`: Bruck's isomorphism $\upsilon : \mathbf{J}(k) \mapsto k$ carrying reguli
  in $\mathcal{S}$ bijectively onto circles in $M(q)$.
* `Papers.arxiv_2610_05514.unitCircle`, `unitRegulus`, `unitOppositeLine`,
  `unitOppositeRegulus`, `unitOppositeRegulus_eq`: the unit circle $N_1 = \{x : x \sigma(x) = 1\}$,
  its regulus $\mathbf{R}$, and its opposite regulus $\mathbf{R}' = \{\mathbf{J}'(k) : k \in N_1\}$.
* `Papers.arxiv_2610_05514.bruckKernelMap`, `bruckKernelMap_preserves_jLine`,
  `bruckKernelMap_regular_on_oppositeRegulus`, `upsilonHom`: Bruck's kernel map
  $\Psi(x, y) = (\omega x, \omega y)$ of order $q + 1$ acting regularly on the lines of each
  opposite regulus, and the group homomorphism $\Upsilon$ onto $\mathrm{Aut}(M(q))$.
-/

@[expose] public section

open scoped OnePoint MatrixGroups

namespace Papers.arxiv_2610_05514

section SpreadAndUpsilon

variable {K : Type*} [Field K]

/-- Spread line $\mathbf{J}(k)$ in $V = K \times K$ viewed over $F = \mathrm{Fix}(\sigma)$:
$\mathbf{J}(\infty) = \{(0, x) : x \in K\}$ and $\mathbf{J}(k) = \{(x, k x) : x \in K\}$ for
$k \in K$. -/
noncomputable def jLine (σ : K ≃+* K) :
    OnePoint K → Submodule (CircleGeometry.miquelianSubfield σ) (K × K)
  | ∞ =>
    LinearMap.range ((LinearMap.inr K K K).restrictScalars (CircleGeometry.miquelianSubfield σ))
  | (k : K) =>
    LinearMap.range
      (((LinearMap.id : K →ₗ[K] K).prod (LinearMap.mulLeft K k)).restrictScalars
        (CircleGeometry.miquelianSubfield σ))

lemma mem_jLine_infty_iff (σ : K ≃+* K) (v : K × K) :
    v ∈ jLine σ ∞ ↔ v.1 = 0 := by
  simp only [jLine, LinearMap.mem_range, LinearMap.coe_restrictScalars, LinearMap.inr_apply]
  refine ⟨?_, fun h ↦ ⟨v.2, Prod.ext h.symm rfl⟩⟩
  rintro ⟨x, rfl⟩; rfl

lemma mem_jLine_coe_iff (σ : K ≃+* K) (k : K) (v : K × K) :
    v ∈ jLine σ k ↔ v.2 = k * v.1 := by
  simp only [jLine, LinearMap.mem_range, LinearMap.coe_restrictScalars, LinearMap.prod_apply]
  refine ⟨?_, fun h ↦ ⟨v.1, Prod.ext rfl h.symm⟩⟩
  rintro ⟨x, rfl⟩; rfl

lemma jLine_injective (σ : K ≃+* K) : Function.Injective (jLine σ) := by
  intro a b hab
  cases a with
  | infty =>
    cases b with
    | infty => rfl
    | coe b =>
      have hv : ((0 : K), (1 : K)) ∈ jLine σ ∞ := (mem_jLine_infty_iff σ _).mpr rfl
      rw [hab, mem_jLine_coe_iff] at hv
      simp at hv
  | coe a =>
    cases b with
    | infty =>
      have hv : ((1 : K), a) ∈ jLine σ a := (mem_jLine_coe_iff σ a _).mpr (mul_one a).symm
      rw [hab, mem_jLine_infty_iff] at hv
      simp at hv
    | coe b =>
      have hv : ((1 : K), a) ∈ jLine σ a := (mem_jLine_coe_iff σ a _).mpr (mul_one a).symm
      rw [hab, mem_jLine_coe_iff] at hv
      simpa using hv

lemma finrank_jLine {σ : K ≃+* K} (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (k : OnePoint K) :
    Module.finrank (CircleGeometry.miquelianSubfield σ) (jLine σ k) = 2 := by
  cases k with
  | infty =>
    let f : K →ₗ[CircleGeometry.miquelianSubfield σ] K × K :=
      (LinearMap.inr K K K).restrictScalars (CircleGeometry.miquelianSubfield σ)
    have hinj : Function.Injective f := fun x y h ↦ congrArg Prod.snd h
    exact (LinearEquiv.ofInjective f hinj).finrank_eq.symm.trans hσ.finrank_eq_two
  | coe a =>
    let f : K →ₗ[CircleGeometry.miquelianSubfield σ] K × K :=
      ((LinearMap.id : K →ₗ[K] K).prod (LinearMap.mulLeft K a)).restrictScalars
        (CircleGeometry.miquelianSubfield σ)
    have hinj : Function.Injective f := fun x y h ↦ congrArg Prod.fst h
    exact (LinearEquiv.ofInjective f hinj).finrank_eq.symm.trans hσ.finrank_eq_two

lemma disjoint_jLine (σ : K ≃+* K) {k₁ k₂ : OnePoint K} (h : k₁ ≠ k₂) :
    Disjoint (jLine σ k₁) (jLine σ k₂) := by
  rw [Submodule.disjoint_def]
  intro v hv₁ hv₂
  cases k₁ with
  | infty =>
    cases k₂ with
    | infty => exact (h rfl).elim
    | coe b =>
      rw [mem_jLine_infty_iff] at hv₁
      rw [mem_jLine_coe_iff] at hv₂
      ext <;> simp [hv₁, hv₂]
  | coe a =>
    cases k₂ with
    | infty =>
      rw [mem_jLine_coe_iff] at hv₁
      rw [mem_jLine_infty_iff] at hv₂
      ext <;> simp [hv₁, hv₂]
    | coe b =>
      rw [mem_jLine_coe_iff] at hv₁ hv₂
      have hab : a ≠ b := fun he ↦ h (congrArg _ he)
      have hx : v.1 = 0 := by
        have : (a - b) * v.1 = 0 := by linear_combination hv₂ - hv₁
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)
      ext <;> simp [hx, hv₁]

lemma exists_mem_jLine (σ : K ≃+* K) (v : K × K) (_hv : v ≠ 0) :
    ∃ k : OnePoint K, v ∈ jLine σ k := by
  by_cases hx : v.1 = 0
  · exact ⟨∞, (mem_jLine_infty_iff σ v).mpr hx⟩
  · exact ⟨((v.2 / v.1 : K) : OnePoint K),
      (mem_jLine_coe_iff σ (v.2 / v.1) v).mpr (div_mul_cancel₀ v.2 hx).symm⟩

/-- The regular Desarguesian spread $\mathcal{S} = \{\mathbf{J}(k) : k \in K \cup \{\infty\}\}$
of $\mathrm{PG}(3, q)$ modeled on $V = K \times K$ over $F = \mathrm{Fix}(\sigma)$. -/
noncomputable def desarguesianSpread (σ : K ≃+* K) :
    Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :=
  Set.range (jLine σ)

lemma desarguesianSpread_def (σ : K ≃+* K) :
    desarguesianSpread σ = Set.range (jLine σ) := rfl

@[simp, grind =] lemma mem_desarguesianSpread_iff (σ : K ≃+* K)
    (U : Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :
    U ∈ desarguesianSpread σ ↔ ∃ k : OnePoint K, jLine σ k = U := Iff.rfl

theorem isSpread_desarguesianSpread {σ : K ≃+* K} (hσ : CircleGeometry.IsQuadraticInvolution σ) :
    Projectivization.IsSpread 2 (desarguesianSpread σ) := by
  refine ⟨⟨?_, ?_⟩, fun v hv ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact finrank_jLine hσ k
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    exact disjoint_jLine σ fun h ↦ hne (congrArg (jLine σ) h)
  · obtain ⟨k, hk⟩ := exists_mem_jLine σ v hv
    exact ⟨jLine σ k, ⟨k, rfl⟩, hk⟩

/-- Matrix action $\tilde{M}_A(x, y) = (A_{11} x + A_{10} y, A_{01} x + A_{00} y)$ on $K \times K$
corresponding to fractional linear action of $A \in \mathrm{GL}(2, K)$ on slopes. -/
private noncomputable def slopeMatrixEquiv (σ : K ≃+* K) (A : GL (Fin 2) K) :
    (K × K) ≃ₗ[CircleGeometry.miquelianSubfield σ] (K × K) :=
  let d : K := A 1 1 * A 0 0 - A 1 0 * A 0 1
  have hd : d ≠ 0 := by
    have := A.det_ne_zero
    rw [Matrix.det_fin_two] at this
    intro h0; apply this; dsimp only [d] at h0; linear_combination h0
  { toFun := fun v ↦ (A 1 1 * v.1 + A 1 0 * v.2, A 0 1 * v.1 + A 0 0 * v.2)
    invFun := fun w ↦ ((A 0 0 * w.1 - A 1 0 * w.2) / d, (-A 0 1 * w.1 + A 1 1 * w.2) / d)
    left_inv := fun v ↦ by
      ext
      · calc (A 0 0 * (A 1 1 * v.1 + A 1 0 * v.2) - A 1 0 * (A 0 1 * v.1 + A 0 0 * v.2)) / d
          _ = (d * v.1) / d := by dsimp only [d]; ring
          _ = v.1 := mul_div_cancel_left₀ v.1 hd
      · calc (-A 0 1 * (A 1 1 * v.1 + A 1 0 * v.2) + A 1 1 * (A 0 1 * v.1 + A 0 0 * v.2)) / d
          _ = (d * v.2) / d := by dsimp only [d]; ring
          _ = v.2 := mul_div_cancel_left₀ v.2 hd
    right_inv := fun w ↦ by
      ext
      · calc A 1 1 * ((A 0 0 * w.1 - A 1 0 * w.2) / d) +
            A 1 0 * ((-A 0 1 * w.1 + A 1 1 * w.2) / d)
          _ = (d * w.1) / d := by dsimp only [d]; ring
          _ = w.1 := mul_div_cancel_left₀ w.1 hd
      · calc A 0 1 * ((A 0 0 * w.1 - A 1 0 * w.2) / d) +
            A 0 0 * ((-A 0 1 * w.1 + A 1 1 * w.2) / d)
          _ = (d * w.2) / d := by dsimp only [d]; ring
          _ = w.2 := mul_div_cancel_left₀ w.2 hd
    map_add' := fun u v ↦ by ext <;> simp <;> ring
    map_smul' := fun r v ↦ by ext <;> simp [Algebra.smul_def] <;> ring }

@[simp] private lemma slopeMatrixEquiv_apply (σ : K ≃+* K) (A : GL (Fin 2) K) (v : K × K) :
    slopeMatrixEquiv σ A v = (A 1 1 * v.1 + A 1 0 * v.2, A 0 1 * v.1 + A 0 0 * v.2) := rfl

private lemma slopeMatrixEquiv_map_jLine (σ : K ≃+* K) (A : GL (Fin 2) K) (z : OnePoint K) :
    (jLine σ z).map (slopeMatrixEquiv σ A).toLinearMap =
      jLine σ (CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk A) z) := by
  classical
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using A.det_ne_zero
  cases z with
  | infty =>
    rw [CircleGeometry.pglToPermHom_mk_infty]
    by_cases h10 : A 1 0 = 0
    · simp only [h10, ↓reduceIte]
      have h00 : A 0 0 ≠ 0 := fun h0 ↦ hdet (by simp [h10, h0])
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_infty_iff,
        slopeMatrixEquiv_apply]
      refine ⟨?_, fun hw ↦ ⟨(0, w.2 / A 0 0), rfl, by
        ext <;> simp [h10, hw, mul_div_cancel₀ _ h00]⟩⟩
      rintro ⟨v, hv0, rfl⟩
      simp [h10, hv0]
    · simp only [h10, ↓reduceIte]
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_infty_iff, mem_jLine_coe_iff,
        slopeMatrixEquiv_apply]
      refine ⟨?_, fun hw ↦ ⟨(0, w.1 / A 1 0), rfl, by
        ext
        · simp [mul_div_cancel₀ _ h10]
        · simp only [mul_zero, zero_add]
          rw [hw]; field_simp [h10]⟩⟩
      rintro ⟨v, hv0, rfl⟩
      simp only [hv0, mul_zero, zero_add]
      field_simp [h10]
  | coe x =>
    rw [CircleGeometry.pglToPermHom_mk_coe]
    by_cases hden : A 1 0 * x + A 1 1 = 0
    · simp only [hden, ↓reduceIte]
      have hnum : A 0 0 * x + A 0 1 ≠ 0 := fun h0 ↦ hdet <| by
        have h11 : A 1 1 = -(A 1 0 * x) := eq_neg_of_add_eq_zero_right hden
        have h01 : A 0 1 = -(A 0 0 * x) := eq_neg_of_add_eq_zero_right h0
        rw [h11, h01]; ring
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_coe_iff, mem_jLine_infty_iff,
        slopeMatrixEquiv_apply]
      refine ⟨?_, fun hw ↦ ⟨(w.2 / (A 0 0 * x + A 0 1), x * (w.2 / (A 0 0 * x + A 0 1))),
        by ring, by
        ext
        · simp only [hw]
          have : A 1 1 * (w.2 / (A 0 0 * x + A 0 1)) + A 1 0 * (x * (w.2 / (A 0 0 * x + A 0 1))) =
              (A 1 0 * x + A 1 1) * (w.2 / (A 0 0 * x + A 0 1)) := by ring
          rw [this, hden, zero_mul]
        · have : A 0 1 * (w.2 / (A 0 0 * x + A 0 1)) + A 0 0 * (x * (w.2 / (A 0 0 * x + A 0 1))) =
              (A 0 0 * x + A 0 1) * (w.2 / (A 0 0 * x + A 0 1)) := by ring
          rw [this, mul_div_cancel₀ _ hnum]⟩⟩
      rintro ⟨v, hv, rfl⟩
      simp only [hv]
      have : A 1 1 * v.1 + A 1 0 * (x * v.1) = (A 1 0 * x + A 1 1) * v.1 := by ring
      rw [this, hden, zero_mul]
    · simp only [hden, ↓reduceIte]
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_coe_iff, slopeMatrixEquiv_apply]
      refine ⟨?_, fun hw ↦ ⟨(w.1 / (A 1 0 * x + A 1 1), x * (w.1 / (A 1 0 * x + A 1 1))),
        by ring, by
        ext
        · have : A 1 1 * (w.1 / (A 1 0 * x + A 1 1)) + A 1 0 * (x * (w.1 / (A 1 0 * x + A 1 1))) =
              (A 1 0 * x + A 1 1) * (w.1 / (A 1 0 * x + A 1 1)) := by ring
          rw [this, mul_div_cancel₀ _ hden]
        · have : A 0 1 * (w.1 / (A 1 0 * x + A 1 1)) + A 0 0 * (x * (w.1 / (A 1 0 * x + A 1 1))) =
              (A 0 0 * x + A 0 1) * (w.1 / (A 1 0 * x + A 1 1)) := by ring
          rw [this, hw]; field_simp [hden]⟩⟩
      rintro ⟨v, hv, rfl⟩
      simp only [hv]
      have h1 : A 1 1 * v.1 + A 1 0 * (x * v.1) = (A 1 0 * x + A 1 1) * v.1 := by ring
      have h2 : A 0 1 * v.1 + A 0 0 * (x * v.1) = (A 0 0 * x + A 0 1) * v.1 := by ring
      rw [h1, h2]
      field_simp [hden]
      have hden' : x * A 1 0 + A 1 1 ≠ 0 := fun h ↦ hden (by linear_combination h)
      rw [mul_div_cancel_right₀ _ hden']

private lemma mem_regulusMember_base_iff (σ : K ≃+* K)
    (c : CircleGeometry.miquelianSubfield σ) (v : K × K) :
    v ∈ Projectivization.regulusMember (jLine σ ∞) (jLine σ ((0 : K) : OnePoint K))
      (jLine σ ((1 : K) : OnePoint K)) c ↔ v.1 = (c : K) * v.2 := by
  rw [Projectivization.mem_regulusMember_iff]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hv_eq, hu₃⟩
    rw [mem_jLine_infty_iff] at hu₁
    rw [mem_jLine_coe_iff] at hu₂ hu₃
    have hu12 : u₁.2 = u₂.1 := by
      change (u₁ + u₂).2 = 1 * (u₁ + u₂).1 at hu₃
      simp only [Prod.snd_add, Prod.fst_add, hu₁, hu₂, zero_mul, add_zero, one_mul,
        zero_add] at hu₃
      exact hu₃
    rw [hv_eq]
    change u₁.1 + (c : K) * u₂.1 = (c : K) * (u₁.2 + (c : K) * u₂.2)
    rw [hu₁, hu₂, hu12]
    ring
  · intro hv
    refine ⟨(0, v.2), (mem_jLine_infty_iff σ _).mpr rfl, (v.2, 0),
      (mem_jLine_coe_iff σ 0 _).mpr (by simp), ?_,
      (mem_jLine_coe_iff σ 1 _).mpr (by simp)⟩
    ext
    · change v.1 = 0 + (c : K) * v.2
      rw [zero_add, hv]
    · change v.2 = v.2 + (c : K) * 0
      ring

private lemma regulusOfThree_base_eq (σ : K ≃+* K) :
    Projectivization.regulusOfThree (jLine σ ∞) (jLine σ ((0 : K) : OnePoint K))
      (jLine σ ((1 : K) : OnePoint K)) =
      jLine σ '' CircleGeometry.miquelianBaseCircle σ := by
  let F := CircleGeometry.miquelianSubfield σ
  ext U
  rw [Projectivization.mem_regulusOfThree_iff, Set.mem_image]
  constructor
  · rintro (rfl | ⟨c, rfl⟩)
    · refine ⟨((0 : K) : OnePoint K), ?_, rfl⟩
      rw [CircleGeometry.coe_mem_miquelianBaseCircle_iff]
      exact F.zero_mem
    · by_cases hc : c = 0
      · subst hc
        refine ⟨∞, CircleGeometry.infty_mem_miquelianBaseCircle σ, ?_⟩
        ext v
        rw [mem_regulusMember_base_iff, mem_jLine_infty_iff]
        simp
      · refine ⟨((c.1⁻¹ : K) : OnePoint K), ?_, ?_⟩
        · rw [CircleGeometry.coe_mem_miquelianBaseCircle_iff]
          exact F.inv_mem c.2
        · ext v
          rw [mem_regulusMember_base_iff, mem_jLine_coe_iff]
          have hc' : c.1 ≠ 0 := Subtype.coe_ne_coe.mpr hc
          exact ⟨fun h ↦ by rw [h, mul_inv_cancel_left₀ hc'],
            fun h ↦ by rw [h, inv_mul_cancel_left₀ hc']⟩
  · rintro ⟨z, hz, rfl⟩
    cases z with
    | infty =>
      refine Or.inr ⟨0, ?_⟩
      ext v
      rw [mem_regulusMember_base_iff, mem_jLine_infty_iff]
      simp
    | coe x =>
      rw [CircleGeometry.coe_mem_miquelianBaseCircle_iff] at hz
      by_cases hx : x = 0
      · subst hx; exact Or.inl rfl
      · let c : F := ⟨x⁻¹, F.inv_mem hz⟩
        refine Or.inr ⟨c, ?_⟩
        ext v
        rw [mem_regulusMember_base_iff, mem_jLine_coe_iff]
        exact ⟨fun h ↦ ((congrArg (x * ·) h).trans (mul_inv_cancel_left₀ hx v.2)).symm,
          fun h ↦ ((congrArg (x⁻¹ * ·) h).trans (inv_mul_cancel_left₀ hx v.1)).symm⟩

theorem regulusOfThree_jLine_eq (σ : K ≃+* K) {k₁ k₂ k₃ : OnePoint K}
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₂₃ : k₂ ≠ k₃) :
    ∃ g : PGL(2, K),
      CircleGeometry.pglToPermHom K g ∞ = k₁ ∧
      CircleGeometry.pglToPermHom K g ((0 : K) : OnePoint K) = k₂ ∧
      CircleGeometry.pglToPermHom K g ((1 : K) : OnePoint K) = k₃ ∧
      Projectivization.regulusOfThree (jLine σ k₁) (jLine σ k₂) (jLine σ k₃) =
        jLine σ '' (CircleGeometry.pglToPermHom K g '' CircleGeometry.miquelianBaseCircle σ) := by
  classical
  obtain ⟨g, ⟨hg1, hg2, hg3⟩, -⟩ := CircleGeometry.existsUnique_pgl_onePoint_three
    (a₁ := ∞) (a₂ := ((0 : K) : OnePoint K)) (a₃ := ((1 : K) : OnePoint K))
    (by simp) (by simp) (by simp) h₁₂ h₁₃ h₂₃
  refine ⟨g, hg1, hg2, hg3, ?_⟩
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  have h1 : (jLine σ ∞).map (slopeMatrixEquiv σ A).toLinearMap = jLine σ k₁ :=
    (slopeMatrixEquiv_map_jLine σ A ∞).trans (congrArg (jLine σ) hg1)
  have h2 : (jLine σ ((0 : K) : OnePoint K)).map (slopeMatrixEquiv σ A).toLinearMap = jLine σ k₂ :=
    (slopeMatrixEquiv_map_jLine σ A ((0 : K) : OnePoint K)).trans (congrArg (jLine σ) hg2)
  have h3 : (jLine σ ((1 : K) : OnePoint K)).map (slopeMatrixEquiv σ A).toLinearMap = jLine σ k₃ :=
    (slopeMatrixEquiv_map_jLine σ A ((1 : K) : OnePoint K)).trans (congrArg (jLine σ) hg3)
  rw [← h1, ← h2, ← h3, ← Projectivization.map_regulusOfThree, regulusOfThree_base_eq,
    ← Set.image_comp, ← Set.image_comp]
  ext U
  simp only [Set.mem_image, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (slopeMatrixEquiv_map_jLine σ A z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, slopeMatrixEquiv_map_jLine σ A z⟩

/-- $\mathcal{S} = \{\mathbf{J}(k)\}$ is a regular spread of $\mathrm{PG}(3, q)$ (Section 2). -/
theorem isRegularSpread_desarguesianSpread {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) :
    Projectivization.IsRegularSpread 2 (desarguesianSpread σ) := by
  let F := CircleGeometry.miquelianSubfield σ
  have _ : FiniteDimensional F K := hσ.finiteDimensional
  have hV : Module.finrank F (K × K) = 2 * 2 := by
    rw [Module.finrank_prod, hσ.finrank_eq_two]
  rw [Projectivization.isRegularSpread_iff]
  refine ⟨isSpread_desarguesianSpread hσ, le_rfl, hV, ?_⟩
  rintro _ _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ ⟨k₃, rfl⟩ h₁₂ h₁₃ h₂₃ W hW
  obtain ⟨g, -, -, -, hreg⟩ := regulusOfThree_jLine_eq σ
    (fun h ↦ h₁₂ (congrArg (jLine σ) h))
    (fun h ↦ h₁₃ (congrArg (jLine σ) h))
    (fun h ↦ h₂₃ (congrArg (jLine σ) h))
  rw [hreg] at hW
  rcases hW with ⟨z, -, rfl⟩
  exact ⟨z, rfl⟩

/-- Bruck's canonical bijection $\upsilon : \mathcal{S} \simeq \mathrm{OnePoint}\,K$ sending
$\mathbf{J}(k) \mapsto k$. -/
noncomputable def upsilonEquiv (σ : K ≃+* K) : desarguesianSpread σ ≃ OnePoint K :=
  (Equiv.ofInjective (jLine σ) (jLine_injective σ)).symm

@[simp, grind =] lemma upsilonEquiv_jLine (σ : K ≃+* K) (k : OnePoint K) :
    upsilonEquiv σ ⟨jLine σ k, ⟨k, rfl⟩⟩ = k :=
  Equiv.ofInjective_symm_apply _ _

@[simp, grind =] lemma jLine_upsilonEquiv (σ : K ≃+* K) (U : desarguesianSpread σ) :
    jLine σ (upsilonEquiv σ U) = U.1 :=
  congrArg Subtype.val ((Equiv.ofInjective (jLine σ) (jLine_injective σ)).apply_symm_apply U)

/-- Bruck's regulus-circle correspondence (Section 2): for any $C \subseteq \mathrm{OnePoint}\,K$,
$\{\mathbf{J}(k) : k \in C\}$ is a regulus in $\mathrm{PG}(3, q)$ iff $C$ is a circle of
$\mathcal{M}(K, \sigma)$. -/
theorem jLine_image_isRegulus_iff [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) (C : Set (OnePoint K)) :
    Projectivization.IsRegulus 2 (jLine σ '' C) ↔ CircleGeometry.IsMiquelianCircle σ C := by
  let F := CircleGeometry.miquelianSubfield σ
  have _ : Finite F := Subtype.finite
  have _ : FiniteDimensional F K := hσ.finiteDimensional
  have hV : Module.finrank F (K × K) = 2 * 2 := by
    rw [Module.finrank_prod, hσ.finrank_eq_two]
  constructor
  · intro hreg
    obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, h12, h13, h23⟩ :=
      Projectivization.exists_three_mem_of_isRegulus hreg
    rcases hU₁ with ⟨k₁, hk₁, rfl⟩
    rcases hU₂ with ⟨k₂, hk₂, rfl⟩
    rcases hU₃ with ⟨k₃, hk₃, rfl⟩
    have hk12 : k₁ ≠ k₂ := fun h ↦ h12 (congrArg (jLine σ) h)
    have hk13 : k₁ ≠ k₃ := fun h ↦ h13 (congrArg (jLine σ) h)
    have hk23 : k₂ ≠ k₃ := fun h ↦ h23 (congrArg (jLine σ) h)
    have heq := Projectivization.eq_regulusOfThree_of_isRegulus hreg
      ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, rfl⟩ ⟨k₃, hk₃, rfl⟩ h12 h13 h23
    obtain ⟨g, -, -, -, hreg3⟩ := regulusOfThree_jLine_eq σ hk12 hk13 hk23
    refine ⟨g, ?_⟩
    have himg : jLine σ '' C =
        jLine σ '' (CircleGeometry.pglToPermHom K g '' CircleGeometry.miquelianBaseCircle σ) :=
      heq.trans hreg3
    ext z
    exact ⟨fun hz ↦ by
      have hz' : jLine σ z ∈
          jLine σ '' (CircleGeometry.pglToPermHom K g '' CircleGeometry.miquelianBaseCircle σ) :=
        himg ▸ ⟨z, hz, rfl⟩
      rcases hz' with ⟨w, hw, hjw⟩
      rwa [← jLine_injective σ hjw],
     fun hz ↦ by
      have hz' : jLine σ z ∈ jLine σ '' C := himg.symm ▸ ⟨z, hz, rfl⟩
      rcases hz' with ⟨w, hw, hjw⟩
      rwa [← jLine_injective σ hjw]⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨g', hg1, hg2, hg3, hreg3⟩ := regulusOfThree_jLine_eq σ
      (k₁ := CircleGeometry.pglToPermHom K g ∞)
      (k₂ := CircleGeometry.pglToPermHom K g ((0 : K) : OnePoint K))
      (k₃ := CircleGeometry.pglToPermHom K g ((1 : K) : OnePoint K))
      ((CircleGeometry.pglToPermHom K g).injective.ne (by simp))
      ((CircleGeometry.pglToPermHom K g).injective.ne (by simp))
      ((CircleGeometry.pglToPermHom K g).injective.ne (by simp))
    have hgg' : g' = g := (CircleGeometry.existsUnique_pgl_onePoint_three
      (a₁ := ∞) (a₂ := ((0 : K) : OnePoint K)) (a₃ := ((1 : K) : OnePoint K))
      (by simp) (by simp) (by simp)
      ((CircleGeometry.pglToPermHom K g).injective.ne (by simp))
      ((CircleGeometry.pglToPermHom K g).injective.ne (by simp))
      ((CircleGeometry.pglToPermHom K g).injective.ne (by simp))).unique
      ⟨hg1, hg2, hg3⟩ ⟨rfl, rfl, rfl⟩
    rw [← hgg', ← hreg3]
    exact Projectivization.isRegulus_regulusOfThree
      (U₁ := jLine σ (CircleGeometry.pglToPermHom K g ∞))
      (U₂ := jLine σ (CircleGeometry.pglToPermHom K g ((0 : K) : OnePoint K)))
      (U₃ := jLine σ (CircleGeometry.pglToPermHom K g ((1 : K) : OnePoint K)))
      le_rfl hV
      (finrank_jLine hσ _) (finrank_jLine hσ _) (finrank_jLine hσ _)
      (disjoint_jLine σ ((CircleGeometry.pglToPermHom K g).injective.ne (by simp)))
      (disjoint_jLine σ ((CircleGeometry.pglToPermHom K g).injective.ne (by simp)))
      (disjoint_jLine σ ((CircleGeometry.pglToPermHom K g).injective.ne (by simp)))

/-- Canonical equivalence between reguli contained in $\mathcal{S}$ and circles of
$\mathcal{M}(K, \sigma)$. -/
noncomputable def regulusCircleEquiv [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) :
    { R : Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) //
        R ⊆ desarguesianSpread σ ∧ Projectivization.IsRegulus 2 R } ≃
      CircleGeometry.MiquelianCircle σ where
  toFun R := ⟨jLine σ ⁻¹' R.1, by
    have himg : jLine σ '' (jLine σ ⁻¹' R.1) = R.1 :=
      Set.image_preimage_eq_of_subset R.2.1
    exact (jLine_image_isRegulus_iff hσ _).mp (himg.symm ▸ R.2.2)⟩
  invFun C := ⟨jLine σ '' C.1, Set.image_subset_range _ _,
    (jLine_image_isRegulus_iff hσ C.1).mpr C.2⟩
  left_inv R := Subtype.ext (Set.image_preimage_eq_of_subset R.2.1)
  right_inv C := Subtype.ext (Set.preimage_image_eq C.1 (jLine_injective σ))

end SpreadAndUpsilon

/-! ### Unit Circle Regulus, Opposite Regulus, and Bruck Kernel Map -/

section UnitCircleAndKernel

variable {K : Type*} [Field K]

/-- Unit circle $N_1 = \{x \in K : x \sigma(x) = 1\}$ embedded in `OnePoint K` (Section 2). -/
def unitCircle (σ : K ≃+* K) : Set (OnePoint K) :=
  { z | ∃ k : K, z = (k : OnePoint K) ∧ k * σ k = 1 }

@[simp, grind =] lemma mem_unitCircle_iff (σ : K ≃+* K) (z : OnePoint K) :
    z ∈ unitCircle σ ↔ ∃ k : K, z = (k : OnePoint K) ∧ k * σ k = 1 := Iff.rfl

lemma infty_notMem_unitCircle (σ : K ≃+* K) : ∞ ∉ unitCircle σ := by
  rintro ⟨k, h, -⟩; exact absurd h (OnePoint.infty_ne_coe k)

lemma coe_mem_unitCircle_iff (σ : K ≃+* K) (k : K) :
    (k : OnePoint K) ∈ unitCircle σ ↔ k * σ k = 1 := by
  simp [unitCircle]

/-- The unit circle $N_1 = \{x : x \sigma(x) = 1\}$ is a circle of $\mathcal{M}(K, \sigma)$
via the Cayley transform $t \mapsto (t - \alpha)/(t - \sigma(\alpha))$ for any
$\alpha \notin \mathrm{Fix}(\sigma)$. -/
theorem unitCircle_isMiquelianCircle {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) :
    CircleGeometry.IsMiquelianCircle σ (unitCircle σ) := by
  classical
  obtain ⟨α, hα⟩ := hσ.exists_notMem_miquelianSubfield
  have hα_ne : α - σ α ≠ 0 := fun h ↦ hα (sub_eq_zero.mp h).symm
  have hA00 : ∀ (M : Matrix (Fin 2) (Fin 2) K) (hM : IsUnit M.det) (i j : Fin 2),
      (Matrix.GeneralLinearGroup.mk'' M hM : GL (Fin 2) K) i j = M i j := fun _ _ _ _ ↦ rfl
  let M₀ : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => -α | 1, 0 => 1 | 1, 1 => -σ α
  have hM₀_det : IsUnit M₀.det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
    simp only [M₀, Matrix.of_apply]
    intro h0; apply hα_ne; linear_combination h0
  let A : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' M₀ hM₀_det
  let g : PGL(2, K) := Matrix.ProjGenLinGroup.mk A
  refine ⟨g, ?_⟩
  ext z
  simp only [Set.mem_image, mem_unitCircle_iff]
  constructor
  · rintro ⟨k, rfl, hk⟩
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨∞, CircleGeometry.infty_mem_miquelianBaseCircle σ, ?_⟩
      rw [CircleGeometry.pglToPermHom_mk_infty]
      simp [A, hA00, M₀]
    · have hk1' : k - 1 ≠ 0 := sub_ne_zero.mpr hk1
      let t : K := (k * σ α - α) / (k - 1)
      have ht_fix : σ t = t := by
        dsimp only [t]
        rw [map_div₀, map_sub, map_sub, map_mul, hσ.2 α, map_one]
        have hsk : σ k ≠ 1 := fun h ↦ hk1 (by
          have : k = k * σ k := by rw [h, mul_one]
          exact this.trans hk)
        have hsk' : σ k - 1 ≠ 0 := sub_ne_zero.mpr hsk
        rw [div_eq_div_iff hsk' hk1']
        linear_combination -(σ α - α) * hk
      have hden : t - σ α ≠ 0 := by
        have : t - σ α = (σ α - α) / (k - 1) := by dsimp only [t]; field_simp [hk1']; ring
        rw [this]
        exact div_ne_zero (fun h ↦ hα_ne (by linear_combination -h)) hk1'
      refine ⟨(t : OnePoint K), CircleGeometry.coe_mem_miquelianBaseCircle_iff.mpr ht_fix, ?_⟩
      rw [CircleGeometry.pglToPermHom_mk_coe]
      have h1 : A 1 0 * t + A 1 1 = t - σ α := by simp [A, hA00, M₀]; ring
      have h0 : A 0 0 * t + A 0 1 = t - α := by simp [A, hA00, M₀]; ring
      rw [h1, h0]
      split_ifs with hden0
      · exact absurd hden0 hden
      · congr 1
        dsimp only [t]
        have hdiff : σ α - α ≠ 0 := fun h ↦ hα_ne (by linear_combination -h)
        field_simp [hk1', hdiff]
        have hnum : k * σ α - α - α * (k - 1) = k * (σ α - α) := by ring
        have hden'' : k * σ α - α - σ α * (k - 1) = σ α - α := by ring
        rw [hnum, hden'', mul_div_cancel_right₀ _ hdiff]
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | infty =>
      refine ⟨1, ?_, by simp⟩
      rw [CircleGeometry.pglToPermHom_mk_infty]
      simp [A, hA00, M₀]
    | coe t =>
      rw [CircleGeometry.coe_mem_miquelianBaseCircle_iff,
        CircleGeometry.mem_miquelianSubfield_iff] at hw
      have hden : t - σ α ≠ 0 := fun h ↦ hα_ne (by
        have ht : t = σ α := sub_eq_zero.mp h
        rw [ht, hσ.2 α] at hw
        exact sub_eq_zero.mpr hw)
      refine ⟨(t - α) / (t - σ α), ?_, ?_⟩
      · rw [CircleGeometry.pglToPermHom_mk_coe]
        have h1 : A 1 0 * t + A 1 1 = t - σ α := by simp [A, hA00, M₀]; ring
        have h0 : A 0 0 * t + A 0 1 = t - α := by simp [A, hA00, M₀]; ring
        rw [h1, h0]
        split_ifs with hden0
        · exact absurd hden0 hden
        · rfl
      · rw [map_div₀, map_sub, map_sub, hw, hσ.2 α]
        have hden' : t - α ≠ 0 := fun h ↦ hden (by
          have ht : t = α := sub_eq_zero.mp h
          subst ht; rw [hw, sub_self])
        field_simp [hden, hden']

/-- Regulus $\mathbf{R} = \{\mathbf{J}(k) : k \sigma(k) = 1\}$ corresponding to the unit circle
$N_1$ (Section 2). -/
noncomputable def unitRegulus (σ : K ≃+* K) :
    Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :=
  jLine σ '' unitCircle σ

lemma unitRegulus_def (σ : K ≃+* K) :
    unitRegulus σ = jLine σ '' unitCircle σ := rfl

/-- Line $\mathbf{J}'(k) = \{(x, k \sigma(x)) : x \in K\}$ in the opposite regulus to
$\mathbf{R}$ (Section 2). -/
def unitOppositeLine (σ : K ≃+* K) (k : K) :
    Submodule (CircleGeometry.miquelianSubfield σ) (K × K) where
  carrier := { v : K × K | v.2 = k * σ v.1 }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change u.2 + v.2 = k * σ (u.1 + v.1)
    rw [map_add, mul_add, hu, hv]
  smul_mem' r {v} hv := by
    have hr : σ r.1 = r.1 := r.2
    change r.1 * v.2 = k * σ (r.1 * v.1)
    rw [map_mul, hr, hv]
    ring

@[simp, grind =] lemma mem_unitOppositeLine_iff (σ : K ≃+* K) (k : K) (v : K × K) :
    v ∈ unitOppositeLine σ k ↔ v.2 = k * σ v.1 := Iff.rfl

lemma finrank_unitOppositeLine {σ : K ≃+* K} (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (k : K) :
    Module.finrank (CircleGeometry.miquelianSubfield σ) (unitOppositeLine σ k) = 2 := by
  let f : K →ₗ[CircleGeometry.miquelianSubfield σ] K × K :=
    { toFun := fun x ↦ (x, k * σ x)
      map_add' := fun x y ↦ by ext <;> simp [map_add, mul_add]
      map_smul' := fun r x ↦ by
        have hr : σ r.1 = r.1 := r.2
        ext
        · rfl
        · change k * σ (r.1 * x) = r.1 * (k * σ x)
          rw [map_mul, hr]; ring }
  have hrange : LinearMap.range f = unitOppositeLine σ k := by
    ext v
    simp only [LinearMap.mem_range, f, LinearMap.coe_mk, AddHom.coe_mk, mem_unitOppositeLine_iff]
    refine ⟨?_, fun hv ↦ ⟨v.1, Prod.ext rfl hv.symm⟩⟩
    rintro ⟨x, rfl⟩; rfl
  rw [← hrange]
  exact (LinearEquiv.ofInjective f fun x y h ↦ congrArg Prod.fst h).finrank_eq.symm.trans
    hσ.finrank_eq_two

/-- Opposite regulus $\mathbf{R}' = \{\mathbf{J}'(k) : k \sigma(k) = 1\}$ to the unit regulus
$\mathbf{R}$ (Section 2). -/
def unitOppositeRegulus (σ : K ≃+* K) :
    Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K)) :=
  { L | ∃ k : K, k * σ k = 1 ∧ L = unitOppositeLine σ k }

/-- $\mathbf{R}' = \{\mathbf{J}'(k) : k \sigma(k) = 1\}$ equals `Projectivization.oppositeRegulus`
of $\mathbf{R}$ (Bruck 1969, recalled in Section 2). -/
theorem unitOppositeRegulus_eq [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) :
    unitOppositeRegulus σ = Projectivization.oppositeRegulus (unitRegulus σ) := by
  have hreg : Projectivization.IsRegulus 2 (unitRegulus σ) :=
    (jLine_image_isRegulus_iff hσ (unitCircle σ)).mpr (unitCircle_isMiquelianCircle hσ)
  have hsub : unitOppositeRegulus σ ⊆ Projectivization.oppositeRegulus (unitRegulus σ) := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Projectivization.mem_oppositeRegulus_iff]
    refine ⟨finrank_unitOppositeLine hσ k, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hdisj
    rcases hz with ⟨c, rfl, hc⟩
    have hdisj' := Submodule.disjoint_def.mp hdisj
    let u : K := k * σ c
    have hu : u * σ u = 1 := by
      dsimp only [u]
      rw [map_mul, hσ.2 c]
      calc k * σ c * (σ k * c) = (k * σ k) * (c * σ c) := by ring
        _ = 1 * 1 := by rw [hk, hc]
        _ = 1 := mul_one 1
    have hex_x : ∃ x : K, x ≠ 0 ∧ c * x = k * σ x := by
      by_cases hu1 : u = -1
      · obtain ⟨α, hα⟩ := hσ.exists_notMem_miquelianSubfield
        let x : K := α - σ α
        have hx0 : x ≠ 0 := fun h ↦ hα (sub_eq_zero.mp h).symm
        have hσx : σ x = -x := by dsimp only [x]; rw [map_sub, hσ.2 α]; ring
        refine ⟨x, hx0, ?_⟩
        have hkc : k = -c := by
          have : k * σ c * c = (-1) * c := congrArg (· * c) hu1
          have hsc : σ c * c = 1 := by rw [mul_comm]; exact hc
          rw [mul_assoc, hsc, mul_one] at this
          simpa using this
        rw [hkc, hσx]; ring
      · let x : K := u + 1
        have hx0 : x ≠ 0 := fun h ↦ hu1 (eq_neg_of_add_eq_zero_left h)
        have hσu : σ u * u = 1 := by rw [mul_comm]; exact hu
        have hux : u * σ x = x := by
          dsimp only [x]
          rw [map_add, map_one, mul_add, mul_one, mul_comm u (σ u), hσu, add_comm]
        refine ⟨x, hx0, ?_⟩
        have h1 : c * (u * σ x) = c * x := congrArg (c * ·) hux
        have hsc : c * σ c = 1 := hc
        dsimp only [u] at h1
        calc c * x = c * (k * σ c * σ x) := h1.symm
          _ = (c * σ c) * (k * σ x) := by ring
          _ = k * σ x := by rw [hsc, one_mul]
    obtain ⟨x, hx0, hmeet⟩ := hex_x
    have hv1 : (x, c * x) ∈ unitOppositeLine σ k := hmeet
    have hv2 : (x, c * x) ∈ jLine σ (c : OnePoint K) :=
      (mem_jLine_coe_iff σ c _).mpr rfl
    exact hx0 (congrArg Prod.fst (hdisj' _ hv1 hv2))
  have hfin : (Projectivization.oppositeRegulus (unitRegulus σ)).Finite := Set.toFinite _
  refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
  have hcard_unit : (unitRegulus σ).ncard = Nat.card (CircleGeometry.miquelianSubfield σ) + 1 :=
    hreg.2.2.2.1
  rw [(Projectivization.isRegulus_oppositeRegulus hreg).2.2.2.1, ← hcard_unit]
  have hbij : unitOppositeRegulus σ ≃ { k : K // k * σ k = 1 } :=
    { toFun := fun L ↦ ⟨L.2.choose, L.2.choose_spec.1⟩
      invFun := fun k ↦ ⟨unitOppositeLine σ k.1, ⟨k.1, k.2, rfl⟩⟩
      left_inv := fun L ↦ Subtype.ext L.2.choose_spec.2.symm
      right_inv := fun k ↦ Subtype.ext <| by
        have hmem : unitOppositeLine σ k.1 ∈ unitOppositeRegulus σ := ⟨k.1, k.2, rfl⟩
        have hspec : unitOppositeLine σ k.1 = unitOppositeLine σ hmem.choose := hmem.choose_spec.2
        have hv : ((1 : K), hmem.choose) ∈ unitOppositeLine σ hmem.choose := by simp
        rw [← hspec, mem_unitOppositeLine_iff, map_one, mul_one] at hv
        exact hv }
  have hbij2 : unitRegulus σ ≃ { k : K // k * σ k = 1 } :=
    (Equiv.Set.image (jLine σ) (unitCircle σ) (jLine_injective σ)).symm.trans
      { toFun := fun z ↦ ⟨z.2.choose, z.2.choose_spec.2⟩
        invFun := fun k ↦ ⟨(k.1 : OnePoint K), ⟨k.1, rfl, k.2⟩⟩
        left_inv := fun z ↦ Subtype.ext z.2.choose_spec.1.symm
        right_inv := fun k ↦ Subtype.ext <| by
          have hz : (k.1 : OnePoint K) ∈ unitCircle σ := ⟨k.1, rfl, k.2⟩
          exact OnePoint.coe_eq_coe.mp hz.choose_spec.1.symm }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_congr hbij2]

/-- Bruck kernel map $\Psi(x, y) = (\omega x, \omega y)$ on $V = K \times K$ over
$F = \mathrm{Fix}(\sigma)$ (Section 2). -/
noncomputable def bruckKernelMap (σ : K ≃+* K) (ω : Kˣ) :
    (K × K) ≃ₗ[CircleGeometry.miquelianSubfield σ] (K × K) where
  toFun v := (ω.1 * v.1, ω.1 * v.2)
  invFun v := (ω⁻¹.1 * v.1, ω⁻¹.1 * v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' u v := by ext <;> simp [mul_add]
  map_smul' r v := by ext <;> simp [Algebra.smul_def] <;> ring

@[simp, grind =] lemma bruckKernelMap_apply (σ : K ≃+* K) (ω : Kˣ) (v : K × K) :
    bruckKernelMap σ ω v = (ω.1 * v.1, ω.1 * v.2) := rfl

lemma bruckKernelMap_pow_apply (σ : K ≃+* K) (ω : Kˣ) (n : ℕ) (v : K × K) :
    (bruckKernelMap σ ω ^ n) v = (ω.1 ^ n * v.1, ω.1 ^ n * v.2) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, bruckKernelMap_apply, ih]
    ext <;> simp [pow_succ', mul_assoc]

/-- $\Psi$ leaves every line $\mathbf{J}(k)$ of the regular spread $\mathcal{S}$ invariant
(Section 2). -/
theorem bruckKernelMap_preserves_jLine (σ : K ≃+* K) (ω : Kˣ) (k : OnePoint K) :
    (jLine σ k).map (bruckKernelMap σ ω).toLinearMap = jLine σ k := by
  cases k with
  | infty =>
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_infty_iff]
    refine ⟨?_, fun hv ↦ ⟨(0, ω⁻¹.1 * v.2), rfl, by ext <;> simp [hv]⟩⟩
    rintro ⟨u, hu, rfl⟩; simp [hu]
  | coe a =>
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_jLine_coe_iff]
    refine ⟨?_, fun hv ↦ ⟨(ω⁻¹.1 * v.1, ω⁻¹.1 * v.2),
      by rw [hv]; ring, by ext <;> simp⟩⟩
    rintro ⟨u, hu, rfl⟩; simp only [bruckKernelMap_apply, hu]; ring

/-- Action of $\Psi$ on the opposite regulus lines $\mathbf{J}'(k)$:
$\Psi(\mathbf{J}'(k)) = \mathbf{J}'(k \omega \sigma(\omega)^{-1})$. -/
lemma bruckKernelMap_map_unitOppositeLine (σ : K ≃+* K) (ω : Kˣ) (k : K) :
    (unitOppositeLine σ k).map (bruckKernelMap σ ω).toLinearMap =
      unitOppositeLine σ (k * ω.1 * (σ ω.1)⁻¹) := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_unitOppositeLine_iff]
  have hσω : σ ω.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ω.ne_zero
  refine ⟨?_, fun hv ↦ ⟨(ω⁻¹.1 * v.1, k * σ (ω⁻¹.1 * v.1)), rfl, ?_⟩⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [bruckKernelMap_apply, hu, map_mul]
    field_simp [hσω]
  · ext
    · simp
    · simp only [bruckKernelMap_apply, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      rw [hv]; field_simp [ω.ne_zero, hσω]

/-- The Bruck kernel map $\Psi(x, y) = (\omega x, \omega y)$ for a primitive element $\omega$ of
$K = \mathbb{F}_{q^2}$ acts with period $q + 1$ and acts regularly on the lines of every
opposite regulus to a regulus contained in $\mathcal{S}$ (Section 2). -/
theorem bruckKernelMap_regular_on_oppositeRegulus [Finite K]
    {σ : K ≃+* K} (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {ω : Kˣ} (hω : IsPrimitiveRoot ω (Nat.card K - 1))
    {R : Set (Submodule (CircleGeometry.miquelianSubfield σ) (K × K))}
    (hRS : R ⊆ desarguesianSpread σ) (hR : Projectivization.IsRegulus 2 R)
    {L : Submodule (CircleGeometry.miquelianSubfield σ) (K × K)}
    (hL : L ∈ Projectivization.oppositeRegulus R) (n : ℕ) :
    L.map ((bruckKernelMap σ ω ^ n).toLinearMap) = L ↔
      (Nat.card (CircleGeometry.miquelianSubfield σ) + 1) ∣ n := by
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have hqK : Nat.card K = q ^ 2 := hσ.natCard_eq_sq
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hq2
  have hq1_le : 1 ≤ q := Nat.succ_le_of_lt hq_pos
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq2
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have hω_pow : ∀ m : ℕ, L.map ((bruckKernelMap σ ω ^ m).toLinearMap) =
      L.map (bruckKernelMap σ (ω ^ m)).toLinearMap := fun m ↦ by
    congr 1; exact LinearEquiv.toLinearMap_inj.mpr (LinearEquiv.ext fun v ↦
      bruckKernelMap_pow_apply σ ω m v)
  rw [hω_pow]
  have hunit : ∀ (L₀ : Submodule F (K × K)), L₀ ∈ Projectivization.oppositeRegulus (unitRegulus σ) →
      (L₀.map (bruckKernelMap σ (ω ^ n)).toLinearMap = L₀ ↔ (q + 1) ∣ n) := by
    intro L₀ hL₀
    rw [← unitOppositeRegulus_eq hσ] at hL₀
    rcases hL₀ with ⟨k, hk, rfl⟩
    have hk0 : k ≠ 0 := left_ne_zero_of_mul (hk.symm ▸ one_ne_zero)
    rw [bruckKernelMap_map_unitOppositeLine]
    have hline_eq : ∀ k₁ k₂ : K, unitOppositeLine σ k₁ = unitOppositeLine σ k₂ ↔ k₁ = k₂ := by
      intro k₁ k₂
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have hv : ((1 : K), k₁) ∈ unitOppositeLine σ k₁ := by simp
      rw [h, mem_unitOppositeLine_iff] at hv
      simpa using hv
    rw [hline_eq]
    have hσωn : σ (ω ^ n).1 ≠ 0 :=
      (map_ne_zero_iff σ σ.injective).mpr (ω ^ n).ne_zero
    have hmul_eq : k * (ω ^ n).1 * (σ (ω ^ n).1)⁻¹ = k ↔ (ω ^ n).1 = σ (ω ^ n).1 := by
      rw [mul_assoc, mul_eq_left₀ hk0, mul_inv_eq_one₀ hσωn]
    rw [hmul_eq, hσ.sigma_eq_pow_natCard]
    change ω.1 ^ n = (ω.1 ^ n) ^ q ↔ (q + 1) ∣ n
    have hpow_eq : (ω.1 ^ n) ^ q = ω.1 ^ (n * q) := (pow_mul ω.1 n q).symm
    rw [hpow_eq]
    have hord : orderOf ω = q ^ 2 - 1 := by
      rw [← hω.eq_orderOf, hqK]
    have hord_val : orderOf ω.1 = q ^ 2 - 1 := by
      simpa [orderOf_units] using hord
    have hle : n ≤ n * q := Nat.le_mul_of_pos_right n hq_pos
    have hpow_iff : ω.1 ^ n = ω.1 ^ (n * q) ↔ (q ^ 2 - 1) ∣ (n * q - n) := by
      have hdecomp : ω.1 ^ (n * q) = ω.1 ^ n * ω.1 ^ (n * q - n) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hdecomp, eq_comm, mul_eq_left₀ (pow_ne_zero n ω.ne_zero), ← orderOf_dvd_iff_pow_eq_one,
        hord_val]
    rw [hpow_iff]
    constructor
    · intro hdvd
      have hfact : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [hq2_ge1, hq1_le]; ring
      have hfact2 : n * q - n = n * (q - 1) := by
        zify [hq1_le, hle]; ring
      rw [hfact, hfact2] at hdvd
      exact Nat.dvd_of_mul_dvd_mul_right hq1_pos hdvd
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      zify [hq2_ge1, hle, hq1_le]
      ring
  let C : CircleGeometry.MiquelianCircle σ :=
    (regulusCircleEquiv hσ ⟨R, hRS, hR⟩)
  have hRC : jLine σ '' C.1 = R := Set.image_preimage_eq_of_subset hRS
  obtain ⟨g₁, hg₁⟩ := C.2
  obtain ⟨g₀, hg₀⟩ := unitCircle_isMiquelianCircle hσ
  have hg_img : CircleGeometry.pglToPermHom K (g₀ * g₁⁻¹) '' C.1 = unitCircle σ := by
    rw [hg₁, hg₀, ← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul]
    congr 2; group
  classical
  induction hgg : g₀ * g₁⁻¹ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [hgg] at hg_img
  let ΦA := slopeMatrixEquiv σ A
  have hΦA_R : (Submodule.map ΦA.toLinearMap) '' R = unitRegulus σ := by
    rw [← hRC, unitRegulus, ← hg_img]
    ext U
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk A) z,
        ⟨z, hz, rfl⟩, (slopeMatrixEquiv_map_jLine σ A z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨jLine σ z, ⟨z, hz, rfl⟩, slopeMatrixEquiv_map_jLine σ A z⟩
  have hL₀ : L.map ΦA.toLinearMap ∈ Projectivization.oppositeRegulus (unitRegulus σ) := by
    rw [Projectivization.mem_oppositeRegulus_iff] at hL ⊢
    refine ⟨ΦA.finrank_map_eq L ▸ hL.1, ?_⟩
    rw [← hΦA_R]
    rintro _ ⟨U, hU, rfl⟩ hdisj
    apply hL.2 U hU
    rw [Submodule.disjoint_def] at hdisj ⊢
    intro v hvL hvU
    exact ΦA.injective (by
      rw [map_zero]
      exact hdisj (ΦA v) ⟨v, hvL, rfl⟩ ⟨v, hvU, rfl⟩)
  have hcomm : ∀ v : K × K, ΦA (bruckKernelMap σ (ω ^ n) v) =
      bruckKernelMap σ (ω ^ n) (ΦA v) := fun v ↦ by
    ext <;> simp [ΦA, slopeMatrixEquiv_apply, bruckKernelMap_apply] <;> ring
  have hconj : L.map (bruckKernelMap σ (ω ^ n)).toLinearMap = L ↔
      (L.map ΦA.toLinearMap).map (bruckKernelMap σ (ω ^ n)).toLinearMap = L.map ΦA.toLinearMap := by
    have hmap : (L.map (bruckKernelMap σ (ω ^ n)).toLinearMap).map ΦA.toLinearMap =
        (L.map ΦA.toLinearMap).map (bruckKernelMap σ (ω ^ n)).toLinearMap := by
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨ΦA v, ⟨v, hv, rfl⟩, (hcomm v).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨bruckKernelMap σ (ω ^ n) v, ⟨v, hv, rfl⟩, hcomm v⟩
    refine ⟨fun h ↦ by rw [← hmap, h], fun h ↦ ?_⟩
    rw [← hmap] at h
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have : ΦA v ∈ (L.map (bruckKernelMap σ (ω ^ n)).toLinearMap).map ΦA.toLinearMap :=
        ⟨v, hv, rfl⟩
      rw [h] at this
      rcases this with ⟨u, hu, hu_eq⟩
      rwa [← ΦA.injective hu_eq]
    · have : ΦA v ∈ (L.map ΦA.toLinearMap) := ⟨v, hv, rfl⟩
      rw [← h] at this
      rcases this with ⟨u, hu, hu_eq⟩
      rwa [← ΦA.injective hu_eq]
  rw [hconj]
  exact hunit (L.map ΦA.toLinearMap) hL₀

/-- The stabilizer subgroup of $\mathcal{S} = \mathrm{desarguesianSpread}\,\sigma$ inside
$\mathrm{GL}_F(K \times K)$. -/
noncomputable def spreadStabilizerSubgroup (σ : K ≃+* K) :
    Subgroup ((K × K) ≃ₗ[CircleGeometry.miquelianSubfield σ] (K × K)) where
  carrier := { Φ | ∀ U ∈ desarguesianSpread σ, U.map Φ.toLinearMap ∈ desarguesianSpread σ }
  mul_mem' {Φ Ψ} hΦ hΨ U hU := by
    have hcomp : U.map (Φ * Ψ).toLinearMap = (U.map Ψ.toLinearMap).map Φ.toLinearMap := by
      ext v
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨u, hu, he⟩ ↦ ⟨Ψ u, ⟨u, hu, rfl⟩, he⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, he⟩ ↦ ⟨u, hu, he⟩⟩
    rw [hcomp]
    exact hΦ _ (hΨ U hU)
  one_mem' U hU := by simpa using hU
  inv_mem' {Φ} hΦ U hU := by
    rcases hU with ⟨k, rfl⟩
    have hsurj : ∀ z : OnePoint K, ∃ w : OnePoint K,
        (jLine σ w).map Φ.toLinearMap = jLine σ z := by
      intro z
      have hne : ∃ v ∈ jLine σ z, v ≠ 0 := by
        cases z with
        | infty => exact ⟨(0, 1), (mem_jLine_infty_iff σ _).mpr rfl, by simp⟩
        | coe a => exact ⟨(1, a), (mem_jLine_coe_iff σ a _).mpr (by simp), by simp⟩
      obtain ⟨v, hvz, hv0⟩ := hne
      have hΦv0 : Φ.symm v ≠ 0 := fun h ↦ hv0 (by simpa using congrArg Φ h)
      obtain ⟨w, hvw⟩ := exists_mem_jLine σ (Φ.symm v) hΦv0
      obtain ⟨z', hz'⟩ := hΦ (jLine σ w) ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      have hv_mem : v ∈ jLine σ z' := hz'.symm ▸ ⟨Φ.symm v, hvw, Φ.apply_symm_apply v⟩
      have hzz' : z' = z := by
        by_contra hne'
        exact hv0 (Submodule.disjoint_def.mp (disjoint_jLine σ hne') v hv_mem hvz)
      exact hzz' ▸ hz'.symm
    obtain ⟨w, hw⟩ := hsurj k
    refine ⟨w, ?_⟩
    rw [← hw]
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, ?_⟩
    · intro hv
      exact ⟨Φ v, ⟨v, hv, rfl⟩, Φ.symm_apply_apply v⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      change Φ.symm (Φ u) ∈ jLine σ w
      rw [Φ.symm_apply_apply]
      exact hu

lemma miquelianAut_ext {σ : K ≃+* K} {α β : (CircleGeometry.miquelianPlane σ).autSubgroup}
    (h : α.1.pointEquiv = β.1.pointEquiv) : α = β := by
  rcases α with ⟨⟨pe1, ce1, re1⟩, hα1, hα2⟩
  rcases β with ⟨⟨pe2, ce2, re2⟩, hβ1, hβ2⟩
  dsimp only at h
  subst h
  have hce : ce1 = ce2 := Equiv.ext fun c ↦ Subtype.ext <| Set.ext fun z ↦ by
    have h1 := hα1 (pe1.symm z) c
    have h2 := hβ1 (pe1.symm z) c
    simp only [Equiv.apply_symm_apply, CircleGeometry.mem_miquelianPlane_circleSet] at h1 h2
    exact h1.trans h2.symm
  have hre : re1 = re2 := Subsingleton.elim _ _
  subst hce hre
  rfl

/-- Permutation of `OnePoint K` induced by a spread-stabilizing semilinear equivalence
$\Phi \in \mathrm{Stab}(\mathcal{S})$ via Bruck's bijection $\upsilon : \mathbf{J}(k) \mapsto k$. -/
noncomputable def spreadStabPointPerm (σ : K ≃+* K) (Φ : spreadStabilizerSubgroup σ) :
    Equiv.Perm (OnePoint K) where
  toFun k := upsilonEquiv σ ⟨(jLine σ k).map Φ.1.toLinearMap, Φ.2 _ ⟨k, rfl⟩⟩
  invFun k := upsilonEquiv σ ⟨(jLine σ k).map Φ.1⁻¹.toLinearMap,
    (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨k, rfl⟩⟩
  left_inv k := by
    apply jLine_injective σ
    have h1 : jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1.toLinearMap, Φ.2 _ ⟨k, rfl⟩⟩) =
        (jLine σ k).map Φ.1.toLinearMap := jLine_upsilonEquiv σ _
    have h2 : jLine σ (upsilonEquiv σ
        ⟨(jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1.toLinearMap, Φ.2 _ ⟨k, rfl⟩⟩)).map
          Φ.1⁻¹.toLinearMap,
         (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨_, rfl⟩⟩) =
        (jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1.toLinearMap, Φ.2 _ ⟨k, rfl⟩⟩)).map
          Φ.1⁻¹.toLinearMap := jLine_upsilonEquiv σ _
    calc jLine σ (upsilonEquiv σ
          ⟨(jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1.toLinearMap, Φ.2 _ ⟨k, rfl⟩⟩)).map
            Φ.1⁻¹.toLinearMap,
           (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨_, rfl⟩⟩)
      _ = (jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1.toLinearMap, Φ.2 _ ⟨k, rfl⟩⟩)).map
            Φ.1⁻¹.toLinearMap := h2
      _ = ((jLine σ k).map Φ.1.toLinearMap).map Φ.1⁻¹.toLinearMap :=
            congrArg (Submodule.map Φ.1⁻¹.toLinearMap) h1
      _ = jLine σ k := by
            ext v
            simp only [Submodule.mem_map, LinearEquiv.coe_coe]
            refine ⟨?_, ?_⟩
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
              have heq : Φ.1⁻¹ (Φ.1 u) = u := Φ.1.symm_apply_apply u
              rwa [heq]
            · intro hv
              exact ⟨Φ.1 v, ⟨v, hv, rfl⟩, Φ.1.symm_apply_apply v⟩
  right_inv k := by
    apply jLine_injective σ
    have h1 : jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1⁻¹.toLinearMap,
        (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨k, rfl⟩⟩) =
        (jLine σ k).map Φ.1⁻¹.toLinearMap := jLine_upsilonEquiv σ _
    have h2 : jLine σ (upsilonEquiv σ
        ⟨(jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1⁻¹.toLinearMap,
          (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨k, rfl⟩⟩)).map Φ.1.toLinearMap,
         Φ.2 _ ⟨_, rfl⟩⟩) =
        (jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1⁻¹.toLinearMap,
          (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨k, rfl⟩⟩)).map Φ.1.toLinearMap :=
      jLine_upsilonEquiv σ _
    calc jLine σ (upsilonEquiv σ
          ⟨(jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1⁻¹.toLinearMap,
            (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨k, rfl⟩⟩)).map Φ.1.toLinearMap,
           Φ.2 _ ⟨_, rfl⟩⟩)
      _ = (jLine σ (upsilonEquiv σ ⟨(jLine σ k).map Φ.1⁻¹.toLinearMap,
            (spreadStabilizerSubgroup σ).inv_mem Φ.2 _ ⟨k, rfl⟩⟩)).map Φ.1.toLinearMap := h2
      _ = ((jLine σ k).map Φ.1⁻¹.toLinearMap).map Φ.1.toLinearMap :=
            congrArg (Submodule.map Φ.1.toLinearMap) h1
      _ = jLine σ k := by
            ext v
            simp only [Submodule.mem_map, LinearEquiv.coe_coe]
            refine ⟨?_, ?_⟩
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
              have heq : Φ.1 (Φ.1⁻¹ u) = u := Φ.1.apply_symm_apply u
              rwa [heq]
            · intro hv
              exact ⟨Φ.1⁻¹ v, ⟨v, hv, rfl⟩, Φ.1.apply_symm_apply v⟩

@[simp] lemma jLine_spreadStabPointPerm (σ : K ≃+* K) (Φ : spreadStabilizerSubgroup σ)
    (k : OnePoint K) :
    jLine σ (spreadStabPointPerm σ Φ k) = (jLine σ k).map Φ.1.toLinearMap :=
  jLine_upsilonEquiv σ _

/-- Bruck's homomorphism $\Upsilon$ from `spreadStabilizerSubgroup σ` into the automorphism group
`(CircleGeometry.miquelianPlane σ).autSubgroup` of $M(q)$, induced by conjugating across
$\upsilon$ (Section 2). -/
noncomputable def upsilonHom [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) :
    spreadStabilizerSubgroup σ →* (CircleGeometry.miquelianPlane σ).autSubgroup where
  toFun Φ :=
    have hp_img : ∀ (Ψ : (K × K) ≃ₗ[CircleGeometry.miquelianSubfield σ] (K × K))
        (hΨ : Ψ ∈ spreadStabilizerSubgroup σ) (c : CircleGeometry.MiquelianCircle σ),
        CircleGeometry.IsMiquelianCircle σ
          ((spreadStabPointPerm σ ⟨Ψ, hΨ⟩) '' c.1) := by
      intro Ψ hΨ c
      rw [← jLine_image_isRegulus_iff hσ]
      have hreg : Projectivization.IsRegulus 2 (jLine σ '' c.1) :=
        (jLine_image_isRegulus_iff hσ c.1).mpr c.2
      have heq : jLine σ '' ((spreadStabPointPerm σ ⟨Ψ, hΨ⟩) '' c.1) =
          (Submodule.map Ψ.toLinearMap) '' (jLine σ '' c.1) := by
        ext U
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          exact ⟨jLine σ k, ⟨k, hk, rfl⟩, (jLine_spreadStabPointPerm σ ⟨Ψ, hΨ⟩ k).symm⟩
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          refine ⟨spreadStabPointPerm σ ⟨Ψ, hΨ⟩ k, ⟨k, hk, rfl⟩, ?_⟩
          exact jLine_spreadStabPointPerm σ ⟨Ψ, hΨ⟩ k
      rw [heq]
      exact hreg.map Ψ
    let cp : Equiv.Perm (CircleGeometry.MiquelianCircle σ) :=
      { toFun := fun c ↦ ⟨(spreadStabPointPerm σ Φ) '' c.1, hp_img Φ.1 Φ.2 c⟩
        invFun := fun c ↦ ⟨(spreadStabPointPerm σ Φ).symm '' c.1,
          hp_img Φ.1⁻¹ ((spreadStabilizerSubgroup σ).inv_mem Φ.2) c⟩
        left_inv := fun c ↦ Subtype.ext <| (spreadStabPointPerm σ Φ).symm_image_image c.1
        right_inv := fun c ↦ Subtype.ext <| (spreadStabPointPerm σ Φ).image_symm_image c.1 }
    ⟨{ pointEquiv := spreadStabPointPerm σ Φ, circleEquiv := cp, relEquiv := Equiv.refl (Fin 0) },
     ⟨fun _ _ ↦ (spreadStabPointPerm σ Φ).injective.mem_set_image, fun i ↦ Fin.elim0 i⟩⟩
  map_one' := miquelianAut_ext <| by
    ext k
    apply jLine_injective σ
    change jLine σ (spreadStabPointPerm σ 1 k) = jLine σ k
    rw [jLine_spreadStabPointPerm]
    ext v; simp
  map_mul' Φ Ψ := miquelianAut_ext <| by
    ext k
    apply jLine_injective σ
    change jLine σ (spreadStabPointPerm σ (Φ * Ψ) k) =
      jLine σ (spreadStabPointPerm σ Φ (spreadStabPointPerm σ Ψ k))
    rw [jLine_spreadStabPointPerm, jLine_spreadStabPointPerm, jLine_spreadStabPointPerm]
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, he⟩ ↦ ⟨Ψ.1 u, ⟨u, hu, rfl⟩, he⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, he⟩ ↦ ⟨u, hu, he⟩⟩

/-- Characterization of the kernel of Bruck's homomorphism $\Upsilon$: it consists precisely of the
stabilizer elements leaving every line of $\mathcal{S}$ invariant (Section 2). -/
theorem ker_upsilonHom_iff [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) (Φ : spreadStabilizerSubgroup σ) :
    Φ ∈ (upsilonHom hσ).ker ↔
      ∀ k : OnePoint K, (jLine σ k).map Φ.1.toLinearMap = jLine σ k := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h k
    have hp : spreadStabPointPerm σ Φ k = k :=
      congrArg (fun α : (CircleGeometry.miquelianPlane σ).autSubgroup ↦ α.1.pointEquiv k) h
    have hj := congrArg (jLine σ) hp
    rwa [jLine_spreadStabPointPerm] at hj
  · intro hfix
    refine miquelianAut_ext <| Equiv.ext fun k ↦ ?_
    apply jLine_injective σ
    change jLine σ (spreadStabPointPerm σ Φ k) = jLine σ k
    rw [jLine_spreadStabPointPerm]
    exact hfix k

/-- Every $\mathrm{PGL}(2, K)$ automorphism of $M(q)$ lies in the image of Bruck's
homomorphism $\Upsilon$ (Section 2). -/
theorem pglAut_mem_range_upsilonHom [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ) (g : PGL(2, K)) :
    (⟨CircleGeometry.pglAut σ g, CircleGeometry.pglAut_mem_autSubgroup σ g⟩ :
      (CircleGeometry.miquelianPlane σ).autSubgroup) ∈ (upsilonHom hσ).range := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  let Φ : spreadStabilizerSubgroup σ :=
    ⟨slopeMatrixEquiv σ A, by
      rintro _ ⟨k, rfl⟩
      exact ⟨CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk A) k,
        (slopeMatrixEquiv_map_jLine σ A k).symm⟩⟩
  refine ⟨Φ, miquelianAut_ext <| Equiv.ext fun k ↦ ?_⟩
  apply jLine_injective σ
  change jLine σ (spreadStabPointPerm σ Φ k) =
    jLine σ (CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk A) k)
  rw [jLine_spreadStabPointPerm]
  exact slopeMatrixEquiv_map_jLine σ A k

end UnitCircleAndKernel

end Papers.arxiv_2610_05514
