module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.BilinearizedPolys

/-!
# Radicals of Bilinearised $q$-Polynomials

This module formalizes Subsection 3.3 of Eimear Byrne, Alain Couvreur, and Lucien François,
*"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`), excluding Lemma 3.16
(which resides in `BilinearizedPolys.lean`):

1. **Unique Component Expansion (Equation (3))**:
   - `rowComponent` ($P_\ell(X)$) and `colComponent` ($Q_\ell(Y)$) extracted from a bilinearised
     $q$-polynomial $F \in \mathscr{M}_{q, L}[X, Y]$.
   - Reconstruction maps `bivarFromRows` and `bivarFromCols` and unique representation theorems
     `existsUnique_rowComponent` and `existsUnique_colComponent`:
     $$F(X, Y) = \sum_{\ell \in \mathbb{N}_0} P_\ell(X) Y^{q^\ell} =
     \sum_{\ell \in \mathbb{N}_0} X^{q^\ell} Q_\ell(Y).$$
   - Evaluation expansions `evalBilinear_eq_sum_rowComponent` and
     `evalBilinear_eq_sum_colComponent`.

2. **Radicals of Bilinearised Polynomials (Proposition 3.17 & Corollary 3.18)**:
   - Proposition 3.17:
     $\bigcap_{\ell \in \mathbb{N}_0} \ker P_\ell \subseteq \mathfrak{Rad}_1(F)$ with equality
     when $q\text{-}\deg_Y F(X, Y) < n$ (`iInf_ker_rowComponent_eq_leftRadical`), and the dual
     statement for $\mathfrak{Rad}_2(F)$ (`iInf_ker_colComponent_eq_rightRadical`).
   - Univariate kernel bound $\dim_F \ker V \le q\text{-}\deg V$
     (`finrank_ker_evalUniLinearMap_le_qDeg`).
   - Corollary 3.18:
     $\dim_F \mathfrak{Rad}_1(F) \le q\text{-}\deg_X F(X, Y)$ when $F \ne 0$ and
     $q\text{-}\deg_Y F < n$ (`finrank_leftRadical_le_qDegX`), and the dual bound for
     $\mathfrak{Rad}_2(F)$ (`finrank_rightRadical_le_qDegY`).

## Main declarations

- `Papers.arxiv_2604_16105.rowComponent`, `Papers.arxiv_2604_16105.colComponent`
- `Papers.arxiv_2604_16105.bivarFromRows`, `Papers.arxiv_2604_16105.bivarFromCols`
- `Papers.arxiv_2604_16105.existsUnique_rowComponent`,
  `Papers.arxiv_2604_16105.existsUnique_colComponent`
- `Papers.arxiv_2604_16105.iInf_ker_rowComponent_eq_leftRadical`,
  `Papers.arxiv_2604_16105.iInf_ker_colComponent_eq_rightRadical`
- `Papers.arxiv_2604_16105.finrank_ker_evalUniLinearMap_le_qDeg`
- `Papers.arxiv_2604_16105.finrank_leftRadical_le_qDegX`,
  `Papers.arxiv_2604_16105.finrank_rightRadical_le_qDegY`

## Source correspondence

- Subsection 3.3, Equation (3),
  Proposition 3.17, and
  Corollary 3.18.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_16105

section RadicalsOfBilinearizedPolys

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The unique linearised $q$-polynomial $P_\ell(X) = \sum_{s_1} F_{(s_1, \ell)} X^{q^{s_1}}$ in
$F(X, Y) = \sum_{\ell \in \mathbb{N}_0} P_\ell(X) Y^{q^\ell}$ (Equation (3)). -/
noncomputable def rowComponent (F_poly : BilinearizedPoly L) (ℓ : ℕ) : LinearizedPoly L :=
  Finsupp.onFinset (F_poly.support.image Prod.fst) (fun s₁ ↦ F_poly (s₁, ℓ)) fun s₁ h ↦
    Finset.mem_image.mpr ⟨(s₁, ℓ), Finsupp.mem_support_iff.mpr h, rfl⟩

/-- The unique linearised $q$-polynomial $Q_\ell(Y) = \sum_{s_2} F_{(\ell, s_2)} Y^{q^{s_2}}$ in
$F(X, Y) = \sum_{\ell \in \mathbb{N}_0} X^{q^\ell} Q_\ell(Y)$ (Equation (3)). -/
noncomputable def colComponent (F_poly : BilinearizedPoly L) (ℓ : ℕ) : LinearizedPoly L :=
  Finsupp.onFinset (F_poly.support.image Prod.snd) (fun s₂ ↦ F_poly (ℓ, s₂)) fun s₂ h ↦
    Finset.mem_image.mpr ⟨(ℓ, s₂), Finsupp.mem_support_iff.mpr h, rfl⟩

@[simp, grind =] lemma rowComponent_apply (F_poly : BilinearizedPoly L) (ℓ s₁ : ℕ) :
    rowComponent F_poly ℓ s₁ = F_poly (s₁, ℓ) := rfl

@[simp, grind =] lemma colComponent_apply (F_poly : BilinearizedPoly L) (ℓ s₂ : ℕ) :
    colComponent F_poly ℓ s₂ = F_poly (ℓ, s₂) := rfl

/-- The bilinearised $q$-polynomial $\sum_{\ell \in \mathbb{N}_0} P_\ell(X) Y^{q^\ell}$
assembled from a finitely supported family $(P_\ell)_{\ell \in \mathbb{N}_0}$ of univariate
linearised $q$-polynomials (Equation (3)). -/
noncomputable def bivarFromRows (P : ℕ →₀ LinearizedPoly L) : BilinearizedPoly L :=
  P.sum fun ℓ P_ℓ ↦ P_ℓ.mapDomain (fun s₁ ↦ (s₁, ℓ))

/-- The bilinearised $q$-polynomial $\sum_{\ell \in \mathbb{N}_0} X^{q^\ell} Q_\ell(Y)$
assembled from a finitely supported family $(Q_\ell)_{\ell \in \mathbb{N}_0}$ of univariate
linearised $q$-polynomials (Equation (3)). -/
noncomputable def bivarFromCols (Q : ℕ →₀ LinearizedPoly L) : BilinearizedPoly L :=
  Q.sum fun ℓ Q_ℓ ↦ Q_ℓ.mapDomain (fun s₂ ↦ (ℓ, s₂))

@[simp, grind =] lemma bivarFromRows_apply (P : ℕ →₀ LinearizedPoly L) (s₁ s₂ : ℕ) :
    bivarFromRows P (s₁, s₂) = P s₂ s₁ := by
  classical
  rw [bivarFromRows, Finsupp.sum_apply]
  change (∑ ℓ ∈ P.support, (P ℓ).mapDomain (fun s₁ ↦ (s₁, ℓ)) (s₁, s₂)) = P s₂ s₁
  by_cases hs₂ : s₂ ∈ P.support
  · rw [Finset.sum_eq_single s₂]
    · exact Finsupp.mapDomain_apply' Set.univ (P s₂) (Set.subset_univ _)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) (Set.mem_univ s₁)
    · intro ℓ _ hne
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      exact hne (Prod.mk.inj hk).2
    · intro habs; exact (habs hs₂).elim
  · rw [Finsupp.notMem_support_iff.mp hs₂, Finsupp.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    have heq : ℓ = s₂ := (Prod.mk.inj hk).2
    exact hs₂ (heq ▸ hℓ)

@[simp, grind =] lemma bivarFromCols_apply (Q : ℕ →₀ LinearizedPoly L) (s₁ s₂ : ℕ) :
    bivarFromCols Q (s₁, s₂) = Q s₁ s₂ := by
  classical
  rw [bivarFromCols, Finsupp.sum_apply]
  change (∑ ℓ ∈ Q.support, (Q ℓ).mapDomain (fun s₂ ↦ (ℓ, s₂)) (s₁, s₂)) = Q s₁ s₂
  by_cases hs₁ : s₁ ∈ Q.support
  · rw [Finset.sum_eq_single s₁]
    · exact Finsupp.mapDomain_apply' Set.univ (Q s₁) (Set.subset_univ _)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (Set.mem_univ s₂)
    · intro ℓ _ hne
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      exact hne (Prod.mk.inj hk).1
    · intro habs; exact (habs hs₁).elim
  · rw [Finsupp.notMem_support_iff.mp hs₁, Finsupp.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    have heq : ℓ = s₁ := (Prod.mk.inj hk).1
    exact hs₁ (heq ▸ hℓ)

/-- **Equation (3)**: Every
$F(X, Y) \in \mathscr{M}_{q, L}[X, Y]$ has a unique representation
$F(X, Y) = \sum_{\ell \in \mathbb{N}_0} P_\ell(X) Y^{q^\ell}$, given by $P_\ell =$
`rowComponent F_poly ℓ`. -/
theorem existsUnique_rowComponent (F_poly : BilinearizedPoly L) :
    ∃! P : ℕ →₀ LinearizedPoly L, bivarFromRows P = F_poly := by
  classical
  let P₀ : ℕ →₀ LinearizedPoly L :=
    Finsupp.onFinset (F_poly.support.image Prod.snd) (rowComponent F_poly) fun ℓ hℓ ↦ by
      by_contra hnot
      apply hℓ
      ext s₁
      rw [rowComponent_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      exact hnot (Finset.mem_image.mpr ⟨(s₁, ℓ), Finsupp.mem_support_iff.mpr hne, rfl⟩)
  refine ⟨P₀, ?_, ?_⟩
  · ext ⟨s₁, s₂⟩
    rw [bivarFromRows_apply]
    rfl
  · intro P hP
    ext ℓ s₁
    have hcoeff := congr_arg (fun G : BilinearizedPoly L ↦ G (s₁, ℓ)) hP
    rw [bivarFromRows_apply] at hcoeff
    exact hcoeff

/-- **Equation (3)**: Every
$F(X, Y) \in \mathscr{M}_{q, L}[X, Y]$ has a unique representation
$F(X, Y) = \sum_{\ell \in \mathbb{N}_0} X^{q^\ell} Q_\ell(Y)$, given by $Q_\ell =$
`colComponent F_poly ℓ`. -/
theorem existsUnique_colComponent (F_poly : BilinearizedPoly L) :
    ∃! Q : ℕ →₀ LinearizedPoly L, bivarFromCols Q = F_poly := by
  classical
  let Q₀ : ℕ →₀ LinearizedPoly L :=
    Finsupp.onFinset (F_poly.support.image Prod.fst) (colComponent F_poly) fun ℓ hℓ ↦ by
      by_contra hnot
      apply hℓ
      ext s₂
      rw [colComponent_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      exact hnot (Finset.mem_image.mpr ⟨(ℓ, s₂), Finsupp.mem_support_iff.mpr hne, rfl⟩)
  refine ⟨Q₀, ?_, ?_⟩
  · ext ⟨s₁, s₂⟩
    rw [bivarFromCols_apply]
    rfl
  · intro Q hQ
    ext ℓ s₂
    have hcoeff := congr_arg (fun G : BilinearizedPoly L ↦ G (ℓ, s₂)) hQ
    rw [bivarFromCols_apply] at hcoeff
    exact hcoeff

/-- Equation (3) evaluation expansion: $F(x, y) = \sum_{\ell} P_\ell(x) y^{q^\ell}$. -/
lemma evalBilinear_eq_sum_rowComponent (F_poly : BilinearizedPoly L) (x y : L) :
    evalBilinear F F_poly x y =
      ∑ ℓ ∈ F_poly.support.image Prod.snd,
        evalUniLinearMap F (rowComponent F_poly ℓ) x * y ^ (Fintype.card F ^ ℓ) := by
  classical
  simp only [evalBilinear_apply]
  have hsub : F_poly.support ⊆
      (F_poly.support.image Prod.fst) ×ˢ (F_poly.support.image Prod.snd) := fun s hs ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs⟩
  rw [Finset.sum_subset hsub (fun s _ hs ↦ by
    rw [Finsupp.notMem_support_iff.mp hs, zero_mul, zero_mul]), Finset.sum_product_right]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only; rw [← Finset.sum_mul, evalUniLinearMap_apply]; congr 1
  have hsub1 : (rowComponent F_poly ℓ).support ⊆ F_poly.support.image Prod.fst :=
    Finsupp.support_onFinset_subset
  rw [← Finset.sum_subset hsub1 (fun s₁ _ hs₁ ↦ by
    rw [← rowComponent_apply F_poly ℓ s₁, Finsupp.notMem_support_iff.mp hs₁, zero_mul])]
  rfl

/-- Equation (3) evaluation expansion: $F(x, y) = \sum_{\ell} x^{q^\ell} Q_\ell(y)$. -/
lemma evalBilinear_eq_sum_colComponent (F_poly : BilinearizedPoly L) (x y : L) :
    evalBilinear F F_poly x y =
      ∑ ℓ ∈ F_poly.support.image Prod.fst,
        evalUniLinearMap F (colComponent F_poly ℓ) y * x ^ (Fintype.card F ^ ℓ) := by
  classical
  simp only [evalBilinear_apply]
  have hsub : F_poly.support ⊆
      (F_poly.support.image Prod.fst) ×ˢ (F_poly.support.image Prod.snd) := fun s hs ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs⟩
  rw [Finset.sum_subset hsub (fun s _ hs ↦ by
    rw [Finsupp.notMem_support_iff.mp hs, zero_mul, zero_mul]), Finset.sum_product]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [evalUniLinearMap_apply, Finset.sum_mul]
  have hsub1 : (colComponent F_poly ℓ).support ⊆ F_poly.support.image Prod.snd :=
    Finsupp.support_onFinset_subset
  rw [← Finset.sum_subset hsub1 (fun s₂ _ hs₂ ↦ by
    rw [← colComponent_apply F_poly ℓ s₂, Finsupp.notMem_support_iff.mp hs₂, zero_mul, zero_mul])]
  exact Finset.sum_congr rfl fun s₂ _ ↦ by dsimp only [colComponent_apply]; ring

/-- Proposition 3.17 (`\label{prop:RadicalPolynomialMultivariable}`, left inclusion):
$\bigcap_{\ell \in \mathbb{N}_0} \ker P_\ell \subseteq \mathfrak{Rad}_1(F)$. -/
lemma iInf_ker_rowComponent_le_leftRadical (F_poly : BilinearizedPoly L) :
    (⨅ ℓ : ℕ, LinearMap.ker (evalUniLinearMap F (rowComponent F_poly ℓ))) ≤
      leftRadicalSubmodule (evalBilinear F F_poly) := by
  intro x hx; rw [Submodule.mem_iInf] at hx; rw [mem_leftRadicalSubmodule]; intro y
  rw [evalBilinear_eq_sum_rowComponent]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have h0 : evalUniLinearMap F (rowComponent F_poly ℓ) x = 0 := hx ℓ
  rw [h0, zero_mul]

/-- Proposition 3.17 (`\label{prop:RadicalPolynomialMultivariable}`, right inclusion):
$\bigcap_{\ell \in \mathbb{N}_0} \ker Q_\ell \subseteq \mathfrak{Rad}_2(F)$. -/
lemma iInf_ker_colComponent_le_rightRadical (F_poly : BilinearizedPoly L) :
    (⨅ ℓ : ℕ, LinearMap.ker (evalUniLinearMap F (colComponent F_poly ℓ))) ≤
      rightRadicalSubmodule (evalBilinear F F_poly) := by
  intro y hy; rw [Submodule.mem_iInf] at hy; rw [mem_rightRadicalSubmodule]; intro x
  rw [evalBilinear_eq_sum_colComponent]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have h0 : evalUniLinearMap F (colComponent F_poly ℓ) y = 0 := hy ℓ
  rw [h0, zero_mul]

/-- Proposition 3.17 (`\label{prop:RadicalPolynomialMultivariable}`, left equality):
if $q\text{-}\deg_Y F(X, Y) < n$, then
$\bigcap_{\ell \in \mathbb{N}_0} \ker P_\ell = \mathfrak{Rad}_1(F)$. -/
theorem iInf_ker_rowComponent_eq_leftRadical {n : ℕ}
    (α : Module.Basis (Fin n) F L) (F_poly : BilinearizedPoly L)
    (hdegY : ∀ s ∈ F_poly.support, s.2 < n) :
    (⨅ ℓ : ℕ, LinearMap.ker (evalUniLinearMap F (rowComponent F_poly ℓ))) =
      leftRadicalSubmodule (evalBilinear F F_poly) := by
  refine le_antisymm (iInf_ker_rowComponent_le_leftRadical F_poly) fun x hx ↦ ?_
  rw [mem_leftRadicalSubmodule] at hx; rw [Submodule.mem_iInf]; intro ℓ; rw [LinearMap.mem_ker]
  by_cases hℓ : ℓ < n
  · let c : Fin n → L := fun i ↦ evalUniLinearMap F (rowComponent F_poly i.1) x
    have hvan : ∀ j : Fin n, evalLinearized F c (α j) = 0 := fun j ↦ by
      have h1 := hx (α j); rw [evalBilinear_eq_sum_rowComponent] at h1
      have hsub : F_poly.support.image Prod.snd ⊆ Finset.image Fin.val Finset.univ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨s.2, hdegY s hs⟩, Finset.mem_univ _, rfl⟩
      have h2 : ∑ m ∈ F_poly.support.image Prod.snd,
          evalUniLinearMap F (rowComponent F_poly m) x * (α j) ^ (Fintype.card F ^ m) =
          ∑ i : Fin n, c i * (α j) ^ (Fintype.card F ^ i.1) := by
        rw [← Finset.sum_image (f := fun m ↦
          evalUniLinearMap F (rowComponent F_poly m) x * (α j) ^ (Fintype.card F ^ m))
          (fun a _ b _ hab ↦ Fin.ext hab)]
        refine Finset.sum_subset hsub fun m _ hm ↦ ?_
        have hzero : rowComponent F_poly m = 0 := by
          ext s₁; rw [rowComponent_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_contra hne
          exact hm (Finset.mem_image.mpr ⟨(s₁, m), Finsupp.mem_support_iff.mpr hne, rfl⟩)
        rw [hzero, evalUniLinearMap_zero, LinearMap.zero_apply, zero_mul]
      rw [evalLinearized_apply, ← h2, h1]
    have henc : gabidulinEncodeLinearMap (F := F) n α c =
        gabidulinEncodeLinearMap (F := F) n α 0 := by
      ext j; rw [LinearMap.map_zero, Pi.zero_apply]; exact hvan j
    exact congr_fun (gabidulinEncodeLinearMap_injective (Nat.le_refl n) α henc) ⟨ℓ, hℓ⟩
  · have hzero : rowComponent F_poly ℓ = 0 := by
      ext s₁; rw [rowComponent_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne; exact hℓ (hdegY (s₁, ℓ) (Finsupp.mem_support_iff.mpr hne))
    rw [hzero, evalUniLinearMap_zero, LinearMap.zero_apply]

/-- Proposition 3.17 (`\label{prop:RadicalPolynomialMultivariable}`, right equality):
if $q\text{-}\deg_X F(X, Y) < n$, then
$\bigcap_{\ell \in \mathbb{N}_0} \ker Q_\ell = \mathfrak{Rad}_2(F)$. -/
theorem iInf_ker_colComponent_eq_rightRadical {n : ℕ}
    (α : Module.Basis (Fin n) F L) (F_poly : BilinearizedPoly L)
    (hdegX : ∀ s ∈ F_poly.support, s.1 < n) :
    (⨅ ℓ : ℕ, LinearMap.ker (evalUniLinearMap F (colComponent F_poly ℓ))) =
      rightRadicalSubmodule (evalBilinear F F_poly) := by
  refine le_antisymm (iInf_ker_colComponent_le_rightRadical F_poly) fun y hy ↦ ?_
  rw [mem_rightRadicalSubmodule] at hy; rw [Submodule.mem_iInf]; intro ℓ; rw [LinearMap.mem_ker]
  by_cases hℓ : ℓ < n
  · let c : Fin n → L := fun i ↦ evalUniLinearMap F (colComponent F_poly i.1) y
    have hvan : ∀ j : Fin n, evalLinearized F c (α j) = 0 := fun j ↦ by
      have h1 := hy (α j); rw [evalBilinear_eq_sum_colComponent] at h1
      have hsub : F_poly.support.image Prod.fst ⊆ Finset.image Fin.val Finset.univ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨s.1, hdegX s hs⟩, Finset.mem_univ _, rfl⟩
      have h2 : ∑ m ∈ F_poly.support.image Prod.fst,
          evalUniLinearMap F (colComponent F_poly m) y * (α j) ^ (Fintype.card F ^ m) =
          ∑ i : Fin n, c i * (α j) ^ (Fintype.card F ^ i.1) := by
        rw [← Finset.sum_image (f := fun m ↦
          evalUniLinearMap F (colComponent F_poly m) y * (α j) ^ (Fintype.card F ^ m))
          (fun a _ b _ hab ↦ Fin.ext hab)]
        refine Finset.sum_subset hsub fun m _ hm ↦ ?_
        have hzero : colComponent F_poly m = 0 := by
          ext s₂; rw [colComponent_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_contra hne
          exact hm (Finset.mem_image.mpr ⟨(m, s₂), Finsupp.mem_support_iff.mpr hne, rfl⟩)
        rw [hzero, evalUniLinearMap_zero, LinearMap.zero_apply, zero_mul]
      rw [evalLinearized_apply, ← h2, h1]
    have henc : gabidulinEncodeLinearMap (F := F) n α c =
        gabidulinEncodeLinearMap (F := F) n α 0 := by
      ext j; rw [LinearMap.map_zero, Pi.zero_apply]; exact hvan j
    exact congr_fun (gabidulinEncodeLinearMap_injective (Nat.le_refl n) α henc) ⟨ℓ, hℓ⟩
  · have hzero : colComponent F_poly ℓ = 0 := by
      ext s₂; rw [colComponent_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne; exact hℓ (hdegX (ℓ, s₂) (Finsupp.mem_support_iff.mpr hne))
    rw [hzero, evalUniLinearMap_zero, LinearMap.zero_apply]

/-- Kernel dimension bound for a non-zero linearised $q$-polynomial:
$\dim_F \ker V \le q\text{-}\deg V$. -/
theorem finrank_ker_evalUniLinearMap_le_qDeg [FiniteDimensional F L]
    (V : LinearizedPoly L) (hV : V ≠ 0) :
    Module.finrank F (LinearMap.ker (evalUniLinearMap F V)) ≤ qDeg V := by
  classical
  have hsupp : V.support.Nonempty := Finsupp.support_nonempty_iff.mpr hV
  let d := qDeg V
  have hd_eq : d = V.support.max' hsupp :=
    le_antisymm (Finset.sup_le fun x hx ↦ Finset.le_max' V.support x hx)
      (Finset.le_sup (f := id) (Finset.max'_mem V.support hsupp))
  have hd_mem : d ∈ V.support := hd_eq ▸ Finset.max'_mem V.support hsupp
  let v : Fin (d + 1) → L := fun i ↦ V i.1
  have heq : evalUniLinearMap F V = RankMetric.skewPolyEval F (frobEquiv (F := F)) v := by
    ext z; rw [evalUniLinearMap_apply, ← evalLinearized_eq_skewPolyEval, evalLinearized_apply]
    have hsub : V.support ⊆ Finset.univ.image (Fin.val : Fin (d + 1) → ℕ) := fun ℓ hℓ ↦
      Finset.mem_image.mpr ⟨⟨ℓ, Nat.lt_succ_of_le (le_qDeg_of_mem_support hℓ)⟩,
        Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_image (f := fun m ↦ V m * z ^ (Fintype.card F ^ m))
      (fun a _ b _ hab ↦ Fin.ext hab)]
    exact Finset.sum_subset hsub fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
  rw [heq]
  exact RankMetric.finrank_ker_skewPolyEval_le_of_last_ne_zero (frobEquiv (F := F))
    (fun x hx ↦ (frobEquiv_fixed_iff_mem_range x).mp hx) v
    (Finsupp.mem_support_iff.mp hd_mem)

/-- Corollary 3.18 (`\label{corol:CorolRadicalPolynomialMulivar}`, left radical):
for non-zero $F(X, Y)$ with $q\text{-}\deg_Y F(X, Y) < n$,
$\dim_F \mathfrak{Rad}_1(F) \le q\text{-}\deg_X F(X, Y)$. -/
theorem finrank_leftRadical_le_qDegX {n : ℕ}
    (α : Module.Basis (Fin n) F L) (F_poly : BilinearizedPoly L) (hF : F_poly ≠ 0)
    (hdegY : ∀ s ∈ F_poly.support, s.2 < n) :
    Module.finrank F (leftRadicalSubmodule (evalBilinear F F_poly)) ≤ qDegX F_poly := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  rcases Finsupp.support_nonempty_iff.mpr hF with ⟨s₀, hs₀⟩
  have hP_ne : rowComponent F_poly s₀.2 ≠ 0 := fun h0 ↦
    Finsupp.mem_support_iff.mp hs₀ (by change rowComponent F_poly s₀.2 s₀.1 = 0; rw [h0]; rfl)
  rw [← iInf_ker_rowComponent_eq_leftRadical α F_poly hdegY]
  have hqdeg : qDeg (rowComponent F_poly s₀.2) ≤ qDegX F_poly := by
    rw [qDeg_def, Finset.sup_le_iff]; intro s₁ hs₁
    rw [Finsupp.mem_support_iff, rowComponent_apply] at hs₁
    exact fst_le_qDegX (Finsupp.mem_support_iff.mpr hs₁)
  exact le_trans (Submodule.finrank_mono (iInf_le _ s₀.2))
    (le_trans (finrank_ker_evalUniLinearMap_le_qDeg _ hP_ne) hqdeg)

/-- Corollary 3.18 (`\label{corol:CorolRadicalPolynomialMulivar}`, right radical):
for non-zero $F(X, Y)$ with $q\text{-}\deg_X F(X, Y) < n$,
$\dim_F \mathfrak{Rad}_2(F) \le q\text{-}\deg_Y F(X, Y)$. -/
theorem finrank_rightRadical_le_qDegY {n : ℕ}
    (α : Module.Basis (Fin n) F L) (F_poly : BilinearizedPoly L) (hF : F_poly ≠ 0)
    (hdegX : ∀ s ∈ F_poly.support, s.1 < n) :
    Module.finrank F (rightRadicalSubmodule (evalBilinear F F_poly)) ≤ qDegY F_poly := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  rcases Finsupp.support_nonempty_iff.mpr hF with ⟨s₀, hs₀⟩
  have hQ_ne : colComponent F_poly s₀.1 ≠ 0 := fun h0 ↦
    Finsupp.mem_support_iff.mp hs₀ (by change colComponent F_poly s₀.1 s₀.2 = 0; rw [h0]; rfl)
  rw [← iInf_ker_colComponent_eq_rightRadical α F_poly hdegX]
  have hqdeg : qDeg (colComponent F_poly s₀.1) ≤ qDegY F_poly := by
    rw [qDeg_def, Finset.sup_le_iff]; intro s₂ hs₂
    rw [Finsupp.mem_support_iff, colComponent_apply] at hs₂
    exact snd_le_qDegY (Finsupp.mem_support_iff.mpr hs₂)
  exact le_trans (Submodule.finrank_mono (iInf_le _ s₀.1))
    (le_trans (finrank_ker_evalUniLinearMap_le_qDeg _ hQ_ne) hqdeg)

end RadicalsOfBilinearizedPolys

end Papers.arxiv_2604_16105
