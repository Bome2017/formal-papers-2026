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

public import Papers.arxiv_2604_16105.Preliminaries

/-!
# Linearised and Bilinearised $q$-Polynomials

This module formalizes Subsection 3.1 (Definitions 3.1–3.4 and Example 3.2) and Lemma 3.16 of
Eimear Byrne, Alain Couvreur, and Lucien François,
*"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Univariate and Bivariate Linearised $q$-Polynomials**:
   - `LinearizedPoly L := ℕ →₀ L` ($\mathscr{M}_{q, L}[Z]$) with $q$-degree `qDeg` and $F$-linear
     evaluation map `evalUniLinearMap`.
   - `BilinearizedPoly L := ℕ × ℕ →₀ L` ($\mathscr{M}_{q, L}[X, Y]$) with support `bivarSupp`,
     partial $q$-degrees `qDegX` and `qDegY` (Definition 3.1), Example 3.2, and $F$-bilinear
     evaluation `evalBilinear` (Proposition 3.3).

2. **Symbolic Composition and Left-Module Structure (Proposition 3.4 & Lemma 3.16)**:
   - Univariate symbolic composition `compUni` making $(\mathscr{M}_{q, L}[Z], +, \circ)$ an
     associative unital non-commutative ring with additive identity and distributivity.
   - Left composition action `compBivar` of $\mathscr{M}_{q, L}[Z]$ on $\mathscr{M}_{q, L}[X, Y]$
     satisfying all left-module axioms over $(\mathscr{M}_{q, L}[Z], +, \circ)$ (Proposition 3.4)
     and evaluation compatibility $(V \circ P)(x, y) = V(P(x, y))$.
   - Composition support bound $\mathrm{Supp}(V \circ f) \subseteq \mathcal{S}_f + \mathcal{S}_V$
     and explicit coefficient sum formula (Lemma 3.16).

## Main declarations

- `Papers.arxiv_2604_16105.LinearizedPoly`, `Papers.arxiv_2604_16105.BilinearizedPoly`,
  `Papers.arxiv_2604_16105.qDeg`, `Papers.arxiv_2604_16105.bivarSupp`,
  `Papers.arxiv_2604_16105.qDegX`, `Papers.arxiv_2604_16105.qDegY`
- `Papers.arxiv_2604_16105.example3_2_poly`, `Papers.arxiv_2604_16105.example3_2_qDegX`,
  `Papers.arxiv_2604_16105.example3_2_qDegY`
- `Papers.arxiv_2604_16105.evalUniLinearMap`, `Papers.arxiv_2604_16105.evalBilinear`
- `Papers.arxiv_2604_16105.frobPowUni`, `Papers.arxiv_2604_16105.compUni`,
  `Papers.arxiv_2604_16105.compUni_assoc`, `Papers.arxiv_2604_16105.evalUniLinearMap_compUni`
- `Papers.arxiv_2604_16105.frobPowBivar`, `Papers.arxiv_2604_16105.compBivar`,
  `Papers.arxiv_2604_16105.compBivar_one_left`, `Papers.arxiv_2604_16105.compBivar_compUni`,
  `Papers.arxiv_2604_16105.evalBilinear_compBivar`
- `Papers.arxiv_2604_16105.compBivar_apply`,
  `Papers.arxiv_2604_16105.supp_compBivar_subset`,
  `Papers.arxiv_2604_16105.compBivar_apply_eq_sum`

## Source correspondence

- Subsection 3.1 (lines 296–337): `LinearizedPoly`, `BilinearizedPoly`, `qDeg`, `qDegX`,
  `qDegY`, `example3_2_qDegX`, `example3_2_qDegY`, `evalUniLinearMap`, `evalBilinear`,
  `compUni`, `compBivar`, `compUni_assoc`, `compBivar_one_left`, `compBivar_compUni`.
- Subsection 3.3: `compBivar_apply`,
  `supp_compBivar_subset`, `compBivar_apply_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_16105

/-! ### Subsection 3.1: Linearised and Bilinearised $q$-Polynomials -/

/-- Univariate linearised $q$-polynomials $\mathscr{M}_{q, L}[Z]$, represented by their finitely
supported coefficient sequence $(v_\ell)_{\ell \in \mathbb{N}_0}$ in $\sum_\ell v_\ell Z^{q^\ell}$
(Subsection 3.1, line 296). -/
abbrev LinearizedPoly (L : Type*) [Zero L] := ℕ →₀ L

/-- Bivariate bilinearised $q$-polynomials $\mathscr{M}_{q, L}[X, Y]$, represented by their
finitely supported coefficient sequence $(F_i)_{i \in \mathbb{N}_0^2}$ in
$\sum_{i} F_i X^{q^{i_1}} Y^{q^{i_2}}$ (Definition 3.1, lines 302--311). -/
abbrev BilinearizedPoly (L : Type*) [Zero L] := (ℕ × ℕ) →₀ L

section PolyDefs

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- The $q$-degree of a univariate linearised $q$-polynomial $V(Z) \in \mathscr{M}_{q, L}[Z]$,
equal to $\max \{\ell \mid v_\ell \ne 0\}$ (with totalized default $0$ when $V = 0$). -/
def qDeg (V : LinearizedPoly L) : ℕ := V.support.sup id

lemma qDeg_def (V : LinearizedPoly L) : qDeg V = V.support.sup id := rfl

@[simp, grind =] lemma qDeg_zero : qDeg (0 : LinearizedPoly L) = 0 := by
  simp [qDeg_def]

/-- Definition 3.1: The support $\mathrm{Supp}(P) = \{i \in \mathbb{N}_0^2 \mid P_i \ne 0\}$ of a
bilinearised $q$-polynomial $P \in \mathscr{M}_{q, L}[X, Y]$. -/
def bivarSupp (P : BilinearizedPoly L) : Finset (ℕ × ℕ) := P.support

lemma bivarSupp_def (P : BilinearizedPoly L) : bivarSupp P = P.support := rfl

@[simp, grind =] lemma mem_bivarSupp (P : BilinearizedPoly L) (i : ℕ × ℕ) :
    i ∈ bivarSupp P ↔ P i ≠ 0 := Finsupp.mem_support_iff

/-- Definition 3.1: The partial $q$-degree $\qdeg_X P = \max \{i_1 \mid i \in \mathrm{Supp}(P)\}$
along $X$ of a bilinearised $q$-polynomial $P \in \mathscr{M}_{q, L}[X, Y]$. -/
def qDegX (P : BilinearizedPoly L) : ℕ := P.support.sup Prod.fst

lemma qDegX_def (P : BilinearizedPoly L) : qDegX P = P.support.sup Prod.fst := rfl

@[simp, grind =] lemma qDegX_zero : qDegX (0 : BilinearizedPoly L) = 0 := by
  simp [qDegX_def]

/-- Definition 3.1: The partial $q$-degree $\qdeg_Y P = \max \{i_2 \mid i \in \mathrm{Supp}(P)\}$
along $Y$ of a bilinearised $q$-polynomial $P \in \mathscr{M}_{q, L}[X, Y]$. -/
def qDegY (P : BilinearizedPoly L) : ℕ := P.support.sup Prod.snd

lemma qDegY_def (P : BilinearizedPoly L) : qDegY P = P.support.sup Prod.snd := rfl

@[simp, grind =] lemma qDegY_zero : qDegY (0 : BilinearizedPoly L) = 0 := by
  simp [qDegY_def]

lemma fst_le_qDegX {P : BilinearizedPoly L} {i : ℕ × ℕ} (hi : i ∈ P.support) : i.1 ≤ qDegX P :=
  Finset.le_sup (f := Prod.fst) hi

lemma snd_le_qDegY {P : BilinearizedPoly L} {i : ℕ × ℕ} (hi : i ∈ P.support) : i.2 ≤ qDegY P :=
  Finset.le_sup (f := Prod.snd) hi

lemma le_qDeg_of_mem_support {V : LinearizedPoly L} {ℓ : ℕ} (hℓ : ℓ ∈ V.support) : ℓ ≤ qDeg V :=
  Finset.le_sup (f := id) hℓ

/-- Example 3.2: The bilinearised $q$-polynomial $F(X, Y) = X^q Y^{q^5} + X Y^q + X^{q^3} Y$. -/
noncomputable def example3_2_poly : BilinearizedPoly L :=
  Finsupp.single (1, 5) 1 + Finsupp.single (0, 1) 1 + Finsupp.single (3, 0) 1

private lemma example3_2_poly_support :
    (example3_2_poly (L := L)).support = {(1, 5), (0, 1), (3, 0)} := by
  classical
  ext ⟨a, b⟩
  simp only [example3_2_poly, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases Decidable.em (1 = a ∧ 5 = b) with ⟨rfl, rfl⟩ | h1; · simp
  rcases Decidable.em (0 = a ∧ 1 = b) with ⟨rfl, rfl⟩ | h2; · simp
  rcases Decidable.em (3 = a ∧ 0 = b) with ⟨rfl, rfl⟩ | h3; · simp
  · have h1' : ¬(a = 1 ∧ b = 5) := fun ⟨ha, hb⟩ ↦ h1 ⟨ha.symm, hb.symm⟩
    have h2' : ¬(a = 0 ∧ b = 1) := fun ⟨ha, hb⟩ ↦ h2 ⟨ha.symm, hb.symm⟩
    have h3' : ¬(a = 3 ∧ b = 0) := fun ⟨ha, hb⟩ ↦ h3 ⟨ha.symm, hb.symm⟩
    simp [h1, h2, h3, h1', h2', h3']

/-- Example 3.2: $\qdeg_X(X^q Y^{q^5} + X Y^q + X^{q^3} Y) = 3$. -/
theorem example3_2_qDegX : qDegX (example3_2_poly (L := L)) = 3 := by
  simp [qDegX_def, example3_2_poly_support]

/-- Example 3.2: $\qdeg_Y(X^q Y^{q^5} + X Y^q + X^{q^3} Y) = 5$. -/
theorem example3_2_qDegY : qDegY (example3_2_poly (L := L)) = 5 := by
  simp [qDegY_def, example3_2_poly_support]

variable (F) in
private lemma frob_pow_apply (k : ℕ) (x : L) :
    (FiniteField.frobeniusAlgHom F L ^ k) x = x ^ (Fintype.card F ^ k) := by
  simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

variable (F) in
private lemma add_pow_card_pow (k : ℕ) (x y : L) :
    (x + y) ^ (Fintype.card F ^ k) = x ^ (Fintype.card F ^ k) + y ^ (Fintype.card F ^ k) := by
  simp only [← frob_pow_apply F, map_add]

variable (F) in
private lemma smul_pow_card_pow (k : ℕ) (a : F) (x : L) :
    (a • x) ^ (Fintype.card F ^ k) = a • (x ^ (Fintype.card F ^ k)) := by
  simp only [← frob_pow_apply F, map_smul]

variable (F) in
/-- Evaluation of a univariate linearised $q$-polynomial $V \in \mathscr{M}_{q, L}[Z]$ as an
$F$-linear endomorphism of $L$. -/
noncomputable def evalUniLinearMap (V : LinearizedPoly L) : L →ₗ[F] L :=
  V.sum fun ℓ v_ℓ ↦
    (LinearMap.mulLeft F v_ℓ).comp ((FiniteField.frobeniusAlgHom F L ^ ℓ).toLinearMap)

@[simp, grind =] lemma evalUniLinearMap_apply (V : LinearizedPoly L) (z : L) :
    evalUniLinearMap F V z = ∑ ℓ ∈ V.support, V ℓ * z ^ (Fintype.card F ^ ℓ) := by
  simp [evalUniLinearMap, Finsupp.sum, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

@[simp] lemma evalUniLinearMap_zero : evalUniLinearMap F (0 : LinearizedPoly L) = 0 := by
  simp [evalUniLinearMap]

lemma evalUniLinearMap_add (V₁ V₂ : LinearizedPoly L) :
    evalUniLinearMap F (V₁ + V₂) = evalUniLinearMap F V₁ + evalUniLinearMap F V₂ := by
  unfold evalUniLinearMap
  exact Finsupp.sum_add_index' (fun _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp [add_mul])

lemma evalUniLinearMap_single (ℓ : ℕ) (v z : L) :
    evalUniLinearMap F (Finsupp.single ℓ v) z = v * z ^ (Fintype.card F ^ ℓ) := by
  unfold evalUniLinearMap
  rw [Finsupp.sum_single_index (by ext; simp)]
  simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma evalUniLinearMap_smul (c : L) (V : LinearizedPoly L) (z : L) :
    evalUniLinearMap F (c • V) z = c * evalUniLinearMap F V z := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V₁ V₂ h₁ h₂ =>
    rw [smul_add, evalUniLinearMap_add, evalUniLinearMap_add, LinearMap.add_apply,
      LinearMap.add_apply, h₁, h₂, mul_add]
  | single ℓ v =>
    rw [Finsupp.smul_single, smul_eq_mul, evalUniLinearMap_single, evalUniLinearMap_single,
      mul_assoc]

variable (F) in
/-- Proposition 3.3: For any bilinearised $q$-polynomial $P \in \mathscr{M}_{q, L}[X, Y]$, the
evaluation map $(x, y) \mapsto P(x, y)$ is bilinear over $F$. -/
noncomputable def evalBilinear (P : BilinearizedPoly L) : L →ₗ[F] L →ₗ[F] L :=
  P.sum fun s c ↦
    LinearMap.mk₂ F (fun x y ↦ c * x ^ (Fintype.card F ^ s.1) * y ^ (Fintype.card F ^ s.2))
      (fun x₁ x₂ y ↦ by rw [add_pow_card_pow F]; ring)
      (fun a x y ↦ by rw [smul_pow_card_pow F, Algebra.smul_def, Algebra.smul_def]; ring)
      (fun x y₁ y₂ ↦ by rw [add_pow_card_pow F]; ring)
      (fun a x y ↦ by rw [smul_pow_card_pow F, Algebra.smul_def, Algebra.smul_def]; ring)

@[simp, grind =] lemma evalBilinear_apply (P : BilinearizedPoly L) (x y : L) :
    evalBilinear F P x y =
      ∑ s ∈ P.support, P s * x ^ (Fintype.card F ^ s.1) * y ^ (Fintype.card F ^ s.2) := by
  simp [evalBilinear, Finsupp.sum, LinearMap.sum_apply]

@[simp] lemma evalBilinear_zero : evalBilinear F (0 : BilinearizedPoly L) = 0 := by ext x y; simp

lemma evalBilinear_add (P₁ P₂ : BilinearizedPoly L) :
    evalBilinear F (P₁ + P₂) = evalBilinear F P₁ + evalBilinear F P₂ := by
  unfold evalBilinear
  exact Finsupp.sum_add_index' (fun _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp [add_mul])

lemma evalBilinear_single (s : ℕ × ℕ) (c x y : L) :
    evalBilinear F (Finsupp.single s c) x y =
      c * x ^ (Fintype.card F ^ s.1) * y ^ (Fintype.card F ^ s.2) := by
  unfold evalBilinear
  rw [Finsupp.sum_single_index (by ext; simp)]
  rfl

lemma evalBilinear_smul (c : L) (P : BilinearizedPoly L) (x y : L) :
    evalBilinear F (c • P) x y = c * evalBilinear F P x y := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ =>
    rw [smul_add, evalBilinear_add, evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.add_apply, h₁, h₂, mul_add]
  | single s a =>
    rw [Finsupp.smul_single, smul_eq_mul, evalBilinear_single, evalBilinear_single]
    ring

/-! ### Univariate Symbolic Composition and Left-Module Structure (Proposition 3.4) -/

variable (F) in
/-- The $\ell$-th Frobenius power $W(Z)^{q^\ell} = \sum_k w_k^{q^\ell} Z^{q^{k + \ell}}$ of a
univariate linearised $q$-polynomial $W \in \mathscr{M}_{q, L}[Z]$. -/
noncomputable def frobPowUni (ℓ : ℕ) : LinearizedPoly L →+ LinearizedPoly L :=
  (Finsupp.mapRange.addMonoidHom (FiniteField.frobeniusAlgHom F L ^ ℓ).toAddMonoidHom).comp
    (Finsupp.mapDomain.addMonoidHom (fun k : ℕ ↦ k + ℓ))

@[simp] lemma frobPowUni_single (ℓ k : ℕ) (c : L) :
    frobPowUni F ℓ (Finsupp.single k c) =
      Finsupp.single (k + ℓ) (c ^ (Fintype.card F ^ ℓ)) := by
  simp [frobPowUni, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma frobPowUni_smul (ℓ : ℕ) (c : L) (W : LinearizedPoly L) :
    frobPowUni F ℓ (c • W) = c ^ (Fintype.card F ^ ℓ) • frobPowUni F ℓ W := by
  induction W using Finsupp.induction_linear with
  | zero => simp
  | add W₁ W₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  | single k a =>
    rw [Finsupp.smul_single, smul_eq_mul, frobPowUni_single, frobPowUni_single,
      Finsupp.smul_single, smul_eq_mul, mul_pow]

lemma frobPowUni_frobPowUni (ℓ₁ ℓ₂ : ℕ) (W : LinearizedPoly L) :
    frobPowUni F ℓ₁ (frobPowUni F ℓ₂ W) = frobPowUni F (ℓ₁ + ℓ₂) W := by
  induction W using Finsupp.induction_linear with
  | zero => simp
  | add W₁ W₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single k c =>
    rw [frobPowUni_single, frobPowUni_single, frobPowUni_single, ← pow_mul, ← pow_add,
      add_comm ℓ₁ ℓ₂, add_assoc]

lemma frobPowUni_apply (ℓ : ℕ) (W : LinearizedPoly L) (t : ℕ) :
    frobPowUni F ℓ W t = if ℓ ≤ t then W (t - ℓ) ^ (Fintype.card F ^ ℓ) else 0 := by
  induction W using Finsupp.induction_linear with
  | zero => simp [zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)]
  | add W₁ W₂ h₁ h₂ =>
    rw [map_add, Finsupp.add_apply, h₁, h₂, Finsupp.add_apply]
    split_ifs with h
    · exact (add_pow_card_pow F ℓ _ _).symm
    · simp
  | single k c =>
    rw [frobPowUni_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : k + ℓ = t
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · exfalso; exact h1 (by omega)
      · exact (zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)).symm
      · rfl

variable (F) in
/-- Symbolic composition $\circ : \mathscr{M}_{q, L}[Z] \times \mathscr{M}_{q, L}[Z] \to
\mathscr{M}_{q, L}[Z]$ sending $(V, W) \mapsto V(W(Z))$ (Proposition 3.4). -/
noncomputable def compUni (V W : LinearizedPoly L) : LinearizedPoly L :=
  V.sum fun ℓ v_ℓ ↦ v_ℓ • frobPowUni F ℓ W

lemma compUni_def (V W : LinearizedPoly L) :
    compUni F V W = V.sum fun ℓ v_ℓ ↦ v_ℓ • frobPowUni F ℓ W := rfl

@[simp] lemma compUni_zero_left (W : LinearizedPoly L) :
    compUni F (0 : LinearizedPoly L) W = 0 := by
  simp [compUni]

@[simp] lemma compUni_zero_right (V : LinearizedPoly L) :
    compUni F V (0 : LinearizedPoly L) = 0 := by
  simp [compUni]

lemma compUni_add_left (V₁ V₂ W : LinearizedPoly L) :
    compUni F (V₁ + V₂) W = compUni F V₁ W + compUni F V₂ W := by
  simp only [compUni]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul L _) (fun _ _ _ ↦ add_smul _ _ _)

lemma compUni_add_right (V W₁ W₂ : LinearizedPoly L) :
    compUni F V (W₁ + W₂) = compUni F V W₁ + compUni F V W₂ := by
  simp only [compUni, map_add, smul_add, Finsupp.sum]
  exact Finset.sum_add_distrib

@[simp] lemma compUni_single_left (ℓ : ℕ) (v : L) (W : LinearizedPoly L) :
    compUni F (Finsupp.single ℓ v) W = v • frobPowUni F ℓ W := by
  simp [compUni]

lemma compUni_smul_left (c : L) (V W : LinearizedPoly L) :
    compUni F (c • V) W = c • compUni F V W := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V₁ V₂ h₁ h₂ => rw [smul_add, compUni_add_left, compUni_add_left, smul_add, h₁, h₂]
  | single ℓ v => rw [Finsupp.smul_single, smul_eq_mul, compUni_single_left, compUni_single_left,
      smul_smul]

@[simp] lemma frobPowUni_zero (W : LinearizedPoly L) :
    frobPowUni F 0 W = W := by
  ext t
  simp [frobPowUni_apply]

lemma compUni_one_left (W : LinearizedPoly L) :
    compUni F (Finsupp.single 0 1) W = W := by
  simp

@[simp] lemma compUni_one_right (V : LinearizedPoly L) :
    compUni F V (Finsupp.single 0 1) = V := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V₁ V₂ h₁ h₂ => rw [compUni_add_left, h₁, h₂]
  | single ℓ v =>
    rw [compUni_single_left, frobPowUni_single, zero_add, one_pow, Finsupp.smul_single,
      smul_eq_mul, mul_one]

/-- Associativity of univariate linearised composition (Proposition 3.4):
$(V_1 \circ V_2) \circ V_3 = V_1 \circ (V_2 \circ V_3)$. -/
theorem compUni_assoc (V₁ V₂ V₃ : LinearizedPoly L) :
    compUni F (compUni F V₁ V₂) V₃ = compUni F V₁ (compUni F V₂ V₃) := by
  induction V₁ using Finsupp.induction_linear with
  | zero => simp
  | add V₁a V₁b ha hb =>
    rw [compUni_add_left, compUni_add_left, compUni_add_left, ha, hb]
  | single ℓ₁ v₁ =>
    rw [compUni_single_left, compUni_smul_left, compUni_single_left]
    induction V₂ using Finsupp.induction_linear with
    | zero => simp
    | add V₂a V₂b ha hb =>
      rw [map_add, compUni_add_left, smul_add, compUni_add_left, map_add, smul_add, ha, hb]
    | single ℓ₂ v₂ =>
      rw [frobPowUni_single, compUni_single_left, compUni_single_left, frobPowUni_smul,
        frobPowUni_frobPowUni, add_comm ℓ₂ ℓ₁, ← mul_smul]

lemma compUni_apply (V W : LinearizedPoly L) (t : ℕ) :
    compUni F V W t =
      ∑ ℓ ∈ V.support.filter (· ≤ t), V ℓ * W (t - ℓ) ^ (Fintype.card F ^ ℓ) := by
  rw [compUni, Finsupp.sum]
  have hsum : (∑ ℓ ∈ V.support, V ℓ • frobPowUni F ℓ W) t =
      ∑ ℓ ∈ V.support, (V ℓ • frobPowUni F ℓ W) t :=
    map_sum (Finsupp.applyAddHom t) (fun ℓ ↦ V ℓ • frobPowUni F ℓ W) V.support
  rw [hsum]
  simp only [Finsupp.smul_apply, smul_eq_mul, frobPowUni_apply, mul_ite, mul_zero,
    ← Finset.sum_filter]

/-- Evaluation compatibility for univariate composition: $(V \circ W)(z) = V(W(z))$. -/
theorem evalUniLinearMap_compUni (V W : LinearizedPoly L) (z : L) :
    evalUniLinearMap F (compUni F V W) z =
      evalUniLinearMap F V (evalUniLinearMap F W z) := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V₁ V₂ h₁ h₂ =>
    rw [compUni_add_left, evalUniLinearMap_add, evalUniLinearMap_add, LinearMap.add_apply,
      LinearMap.add_apply, h₁, h₂]
  | single ℓ v =>
    rw [compUni_single_left, evalUniLinearMap_smul, evalUniLinearMap_single]
    congr 1
    induction W using Finsupp.induction_linear with
    | zero => simp [zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)]
    | add W₁ W₂ h₁ h₂ =>
      rw [map_add, evalUniLinearMap_add, evalUniLinearMap_add, LinearMap.add_apply,
        LinearMap.add_apply, h₁, h₂, add_pow_card_pow F]
    | single k w =>
      rw [frobPowUni_single, evalUniLinearMap_single, evalUniLinearMap_single, mul_pow,
        ← pow_mul, ← pow_add, add_comm k ℓ]

/-! ### Left Composition on Bilinearised Polynomials and Lemma 3.16 -/

variable (F) in
/-- The $\ell$-th Frobenius power $P(X, Y)^{q^\ell} = \sum_{s} P_s^{q^\ell} X^{q^{s_1+\ell}}
Y^{q^{s_2+\ell}}$ of a bilinearised $q$-polynomial $P \in \mathscr{M}_{q, L}[X, Y]$. -/
noncomputable def frobPowBivar (ℓ : ℕ) : BilinearizedPoly L →+ BilinearizedPoly L :=
  (Finsupp.mapRange.addMonoidHom (FiniteField.frobeniusAlgHom F L ^ ℓ).toAddMonoidHom).comp
    (Finsupp.mapDomain.addMonoidHom (fun s : ℕ × ℕ ↦ diagShift s ℓ))

@[simp] lemma frobPowBivar_single (ℓ : ℕ) (s : ℕ × ℕ) (c : L) :
    frobPowBivar F ℓ (Finsupp.single s c) =
      Finsupp.single (diagShift s ℓ) (c ^ (Fintype.card F ^ ℓ)) := by
  simp [frobPowBivar, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma frobPowBivar_smul (ℓ : ℕ) (c : L) (P : BilinearizedPoly L) :
    frobPowBivar F ℓ (c • P) = c ^ (Fintype.card F ^ ℓ) • frobPowBivar F ℓ P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  | single s a =>
    rw [Finsupp.smul_single, smul_eq_mul, frobPowBivar_single, frobPowBivar_single,
      Finsupp.smul_single, smul_eq_mul, mul_pow]

lemma frobPowBivar_frobPowBivar (ℓ₁ ℓ₂ : ℕ) (P : BilinearizedPoly L) :
    frobPowBivar F ℓ₁ (frobPowBivar F ℓ₂ P) = frobPowBivar F (ℓ₁ + ℓ₂) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single s c =>
    rw [frobPowBivar_single, frobPowBivar_single, frobPowBivar_single, diagShift_add,
      ← pow_mul, ← pow_add, add_comm ℓ₁ ℓ₂]

lemma frobPowBivar_apply (ℓ : ℕ) (P : BilinearizedPoly L) (t : ℕ × ℕ) :
    frobPowBivar F ℓ P t =
      if ℓ ≤ t.1 ∧ ℓ ≤ t.2 then P (t.1 - ℓ, t.2 - ℓ) ^ (Fintype.card F ^ ℓ) else 0 := by
  induction P using Finsupp.induction_linear with
  | zero =>
    simp [zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)]
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, Finsupp.add_apply, h₁, h₂, Finsupp.add_apply]
    split_ifs with h
    · exact (add_pow_card_pow F ℓ _ _).symm
    · simp
  | single s c =>
    rw [frobPowBivar_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : diagShift s ℓ = t
    · subst h1
      simp [diagShift_apply]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · exfalso; apply h1
        ext
        · simp [diagShift_apply, h3, Nat.sub_add_cancel h2.1]
        · simp [diagShift_apply, h3, Nat.sub_add_cancel h2.2]
      · exact (zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)).symm
      · rfl

variable (F) in
/-- Proposition 3.4: External left composition
$\circ : \mathscr{M}_{q, L}[Z] \times \mathscr{M}_{q, L}[X, Y] \to \mathscr{M}_{q, L}[X, Y]$
sending $(V(Z), P(X, Y)) \mapsto V(P(X, Y))$. -/
noncomputable def compBivar (V : LinearizedPoly L) (P : BilinearizedPoly L) :
    BilinearizedPoly L :=
  V.sum fun ℓ v_ℓ ↦ v_ℓ • frobPowBivar F ℓ P

lemma compBivar_def (V : LinearizedPoly L) (P : BilinearizedPoly L) :
    compBivar F V P = V.sum fun ℓ v_ℓ ↦ v_ℓ • frobPowBivar F ℓ P := rfl

@[simp] lemma compBivar_zero_left (P : BilinearizedPoly L) :
    compBivar F (0 : LinearizedPoly L) P = 0 := by
  simp [compBivar]

@[simp] lemma compBivar_zero_right (V : LinearizedPoly L) :
    compBivar F V (0 : BilinearizedPoly L) = 0 := by
  simp [compBivar]

lemma compBivar_add_left (V₁ V₂ : LinearizedPoly L) (P : BilinearizedPoly L) :
    compBivar F (V₁ + V₂) P = compBivar F V₁ P + compBivar F V₂ P := by
  simp only [compBivar]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul L _) (fun _ _ _ ↦ add_smul _ _ _)

lemma compBivar_add_right (V : LinearizedPoly L) (P₁ P₂ : BilinearizedPoly L) :
    compBivar F V (P₁ + P₂) = compBivar F V P₁ + compBivar F V P₂ := by
  simp only [compBivar, map_add, smul_add, Finsupp.sum]
  exact Finset.sum_add_distrib

@[simp] lemma compBivar_single_left (ℓ : ℕ) (v : L) (P : BilinearizedPoly L) :
    compBivar F (Finsupp.single ℓ v) P = v • frobPowBivar F ℓ P := by simp [compBivar]

lemma compBivar_smul_left (c : L) (V : LinearizedPoly L) (P : BilinearizedPoly L) :
    compBivar F (c • V) P = c • compBivar F V P := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V₁ V₂ h₁ h₂ => rw [smul_add, compBivar_add_left, compBivar_add_left, smul_add, h₁, h₂]
  | single ℓ v => rw [Finsupp.smul_single, smul_eq_mul, compBivar_single_left,
      compBivar_single_left, smul_smul]

@[simp] lemma frobPowBivar_zero (P : BilinearizedPoly L) :
    frobPowBivar F 0 P = P := by
  ext ⟨t₁, t₂⟩
  simp [frobPowBivar_apply]

/-- Proposition 3.4: Left identity law $Z \circ P(X, Y) = P(X, Y)$. -/
theorem compBivar_one_left (P : BilinearizedPoly L) :
    compBivar F (Finsupp.single 0 1) P = P := by
  simp

/-- Proposition 3.4: Mixed associativity law $(V_1 \circ V_2) \circ P = V_1 \circ (V_2 \circ P)$
for the left module $(\mathscr{M}_{q, L}[X, Y], +)$ over $(\mathscr{M}_{q, L}[Z], +, \circ)$. -/
theorem compBivar_compUni (V₁ V₂ : LinearizedPoly L) (P : BilinearizedPoly L) :
    compBivar F (compUni F V₁ V₂) P = compBivar F V₁ (compBivar F V₂ P) := by
  induction V₁ using Finsupp.induction_linear with
  | zero => simp
  | add V₁a V₁b ha hb =>
    rw [compUni_add_left, compBivar_add_left, compBivar_add_left, ha, hb]
  | single ℓ₁ v₁ =>
    rw [compUni_single_left, compBivar_smul_left, compBivar_single_left]
    induction V₂ using Finsupp.induction_linear with
    | zero => simp
    | add V₂a V₂b ha hb =>
      rw [map_add, compBivar_add_left, smul_add, compBivar_add_left, map_add, smul_add, ha, hb]
    | single ℓ₂ v₂ =>
      rw [frobPowUni_single, compBivar_single_left, compBivar_single_left, frobPowBivar_smul,
        frobPowBivar_frobPowBivar, add_comm ℓ₂ ℓ₁, ← mul_smul]

/-- Lemma 3.16: Explicit coefficient formula for
$V(f(X, Y))$ at the monomial $X^{q^{t_1}} Y^{q^{t_2}}$:
$$(V \circ f)_t = \sum_{\substack{\ell \in \mathrm{Supp}(V) \\ \ell \le t_1, \ell \le t_2}}
v_\ell f_{(t_1 - \ell, t_2 - \ell)}^{q^\ell}.$$ -/
theorem compBivar_apply (V : LinearizedPoly L) (f : BilinearizedPoly L) (t : ℕ × ℕ) :
    compBivar F V f t =
      ∑ ℓ ∈ V.support.filter (fun ℓ ↦ ℓ ≤ t.1 ∧ ℓ ≤ t.2),
        V ℓ * f (t.1 - ℓ, t.2 - ℓ) ^ (Fintype.card F ^ ℓ) := by
  rw [compBivar, Finsupp.sum]
  have hsum : (∑ ℓ ∈ V.support, V ℓ • frobPowBivar F ℓ f) t =
      ∑ ℓ ∈ V.support, (V ℓ • frobPowBivar F ℓ f) t :=
    map_sum (Finsupp.applyAddHom t) (fun ℓ ↦ V ℓ • frobPowBivar F ℓ f) V.support
  rw [hsum]
  simp only [Finsupp.smul_apply, smul_eq_mul, frobPowBivar_apply, mul_ite, mul_zero,
    ← Finset.sum_filter]

/-- Lemma 3.16: If $\mathrm{Supp}(V) \subseteq \mathcal{S}_V$
and $\mathrm{Supp}(f) \subseteq \mathcal{S}_f$, then
$\mathrm{Supp}(V(f(X, Y))) \subseteq \mathcal{S}_f + \mathcal{S}_V$, and for every $t$, the
coefficient of $X^{q^{t_1}} Y^{q^{t_2}}$ in $V(f(X, Y))$ equals
$\sum_{\ell \in \mathcal{S}_V, t - \ell \in \mathcal{S}_f} v_\ell f_{t - \ell}^{q^\ell}$. -/
theorem supp_compBivar_subset {V : LinearizedPoly L} {f : BilinearizedPoly L}
    {SV : Finset ℕ} {Sf : Finset (ℕ × ℕ)} (hV : V.support ⊆ SV) (hf : f.support ⊆ Sf) :
    (compBivar F V f).support ⊆ diagSetAdd Sf SV := by
  intro t ht
  rw [Finsupp.mem_support_iff, compBivar_apply] at ht
  obtain ⟨ℓ, hℓ_filt, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rcases Finset.mem_filter.mp hℓ_filt with ⟨hℓV, hℓ1, hℓ2⟩
  have hf_ne : f (t.1 - ℓ, t.2 - ℓ) ≠ 0 := fun h0 ↦
    hterm (by rw [h0, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero])
  rw [mem_diagSetAdd]
  refine ⟨(t.1 - ℓ, t.2 - ℓ), hf (Finsupp.mem_support_iff.mpr hf_ne), ℓ, hV hℓV, ?_⟩
  ext <;> simp [diagShift_apply, Nat.sub_add_cancel hℓ1, Nat.sub_add_cancel hℓ2]

/-- Lemma 3.16: Over prescribed support supersets
$\mathcal{S}_V$ and $\mathcal{S}_f$, the coefficient of $X^{q^{t_1}} Y^{q^{t_2}}$ in $V(f(X, Y))$
is $\sum_{\ell \in \mathcal{S}_V,\; t - \ell \in \mathcal{S}_f} v_\ell f_{t - \ell}^{q^\ell}$. -/
theorem compBivar_apply_eq_sum {V : LinearizedPoly L} {f : BilinearizedPoly L}
    {SV : Finset ℕ} {Sf : Finset (ℕ × ℕ)}
    (hV : V.support ⊆ SV) (hf : f.support ⊆ Sf) (t : ℕ × ℕ) :
    compBivar F V f t =
      ∑ ℓ ∈ SV.filter (fun ℓ ↦ ℓ ≤ t.1 ∧ ℓ ≤ t.2 ∧ (t.1 - ℓ, t.2 - ℓ) ∈ Sf),
        V ℓ * f (t.1 - ℓ, t.2 - ℓ) ^ (Fintype.card F ^ ℓ) := by
  rw [compBivar_apply]
  have h1 :
      (∑ ℓ ∈ V.support.filter (fun ℓ ↦ ℓ ≤ t.1 ∧ ℓ ≤ t.2 ∧ (t.1 - ℓ, t.2 - ℓ) ∈ Sf),
        V ℓ * f (t.1 - ℓ, t.2 - ℓ) ^ (Fintype.card F ^ ℓ)) =
      ∑ ℓ ∈ V.support.filter (fun ℓ ↦ ℓ ≤ t.1 ∧ ℓ ≤ t.2),
        V ℓ * f (t.1 - ℓ, t.2 - ℓ) ^ (Fintype.card F ^ ℓ) := by
    refine Finset.sum_subset (fun ℓ hℓ ↦ ?_) (fun ℓ hℓ hnot ↦ ?_)
    · rcases Finset.mem_filter.mp hℓ with ⟨hVℓ, h1, h2, _⟩
      exact Finset.mem_filter.mpr ⟨hVℓ, h1, h2⟩
    · rcases Finset.mem_filter.mp hℓ with ⟨hVℓ, h1, h2⟩
      have hnotSf : (t.1 - ℓ, t.2 - ℓ) ∉ Sf := fun hSf ↦
        hnot (Finset.mem_filter.mpr ⟨hVℓ, h1, h2, hSf⟩)
      have hf0 : f (t.1 - ℓ, t.2 - ℓ) = 0 :=
        Finsupp.notMem_support_iff.mp (fun hsupp ↦ hnotSf (hf hsupp))
      rw [hf0, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]
  rw [← h1]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hV) (fun ℓ hℓ hnot ↦ ?_)
  rcases Finset.mem_filter.mp hℓ with ⟨_, h1, h2, hSf⟩
  have hnotV : ℓ ∉ V.support := fun hVℓ ↦ hnot (Finset.mem_filter.mpr ⟨hVℓ, h1, h2, hSf⟩)
  rw [Finsupp.notMem_support_iff.mp hnotV, zero_mul]

/-- Evaluation compatibility for `compBivar`: $(V \circ P)(x, y) = V(P(x, y))$. -/
theorem evalBilinear_compBivar (V : LinearizedPoly L) (P : BilinearizedPoly L) (x y : L) :
    evalBilinear F (compBivar F V P) x y =
      evalUniLinearMap F V (evalBilinear F P x y) := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V₁ V₂ h₁ h₂ =>
    rw [compBivar_add_left, evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂,
      evalUniLinearMap_add, LinearMap.add_apply]
  | single ℓ v =>
    rw [compBivar_single_left, evalUniLinearMap_single]
    induction P using Finsupp.induction_linear with
    | zero =>
      simp [zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)]
    | add P₁ P₂ hP₁ hP₂ =>
      rw [map_add, smul_add, evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply,
        evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply, hP₁, hP₂,
        add_pow_card_pow F, mul_add]
    | single s c =>
      rw [frobPowBivar_single, Finsupp.smul_single, smul_eq_mul, evalBilinear_single,
        evalBilinear_single, diagShift_apply]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        add_comm s.1 ℓ, add_comm s.2 ℓ]
      ring

end PolyDefs

end Papers.arxiv_2604_16105
