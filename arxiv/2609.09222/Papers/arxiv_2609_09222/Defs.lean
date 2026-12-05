module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Spectral Algebras of Abelian Cayley Graphs: Core Definitions and Quotient Presentation

This module sets up the foundational objects and basic algebraic theorems for the spectral
algebra of a finite graph and of an abelian Cayley graph (`arXiv:2609.09222`, Sections 2–3):

1. **Symmetric connection sets and Cayley adjacency** (`IsSymmetricConnectionSet`,
   `addCayley_adj_iff_sub_mem`, `adjMatrix_addCayley_apply`, `isRegularOfDegree_addCayley`):
   for an additive abelian group $G$ and a subset $S \subseteq G$ with $0 \notin S$ and $-S = S$,
   characterizes adjacency in `SimpleGraph.addCayley S`, its adjacency matrix entries, and its
   $|S|$-regularity.
2. **Character sums and eigenvalue bounds** (`charSum`, `charSum_neg_eq_charSum`,
   `charSum_zero_eq_card`, `norm_charSum_le`): defines $\lambda_\chi = \sum_{s \in S} \chi(s)$
   for additive characters $\chi : G \to R$ and establishes $\lambda_{\chi^{-1}} = \lambda_\chi$,
   $\lambda_{\chi_0} = |S|$, and $\|\lambda_\chi\| \le |S|$ when $\|\chi(s)\| = 1$.
3. **Spectral algebra, quotient-ring presentation, and semisimplicity criterion**
   (`spectralAlgebra`, `spectralAlgebraEquivQuotientMinpoly`,
   `finrank_spectralAlgebra_eq_natDegree_minpoly`,
   `isSemisimpleRing_spectralAlgebra_iff_squarefree`): defines $\mathcal{A}_K(\Gamma) = K[A]
   \subseteq M_V(K)$, proves $\mathcal{A}_K(\Gamma) \simeq_a[K] K[X]/(m_{\Gamma, K})$ with
   $\dim_K \mathcal{A}_K(\Gamma) = \deg m_{\Gamma, K}$, and shows that $\mathcal{A}_K(\Gamma)$ is
   semisimple if and only if $m_{\Gamma, K}$ is squarefree.

## Main declarations

- `Papers.arxiv_2609_09222.IsSymmetricConnectionSet`,
  `Papers.arxiv_2609_09222.addCayley_adj_iff_sub_mem`,
  `Papers.arxiv_2609_09222.adjMatrix_addCayley_apply`,
  `Papers.arxiv_2609_09222.isRegularOfDegree_addCayley`.
- `Papers.arxiv_2609_09222.charSum`, `Papers.arxiv_2609_09222.charSum_neg_eq_charSum`,
  `Papers.arxiv_2609_09222.charSum_zero_eq_card`, `Papers.arxiv_2609_09222.norm_charSum_le`.
- `Papers.arxiv_2609_09222.spectralAlgebra`,
  `Papers.arxiv_2609_09222.spectralAlgebraEquivQuotientMinpoly`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_eq_natDegree_minpoly`,
  `Papers.arxiv_2609_09222.isSemisimpleRing_spectralAlgebra_iff_squarefree`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Sections 2–3):
- Section 2: `IsSymmetricConnectionSet`, `addCayley_adj_iff_sub_mem`,
  `adjMatrix_addCayley_apply`, `isRegularOfDegree_addCayley`.
- Equation (2.1) & Lemma 2.2: `charSum`,
  `charSum_neg_eq_charSum`, `charSum_zero_eq_card`, `norm_charSum_le`.
- Definition 3.1: `spectralAlgebra`.
- Proposition 3.2: `spectralAlgebraEquivQuotientMinpoly`,
  `finrank_spectralAlgebra_eq_natDegree_minpoly`.
- Proposition 3.3: `isSemisimpleRing_spectralAlgebra_iff_squarefree`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 2: Symmetric Connection Sets and Cayley Graphs -/

section CayleyGraph

/-- A subset $S$ of an additive group $G$ is a **symmetric connection set** if $0 \notin S$ and
$-S = S$. -/
def IsSymmetricConnectionSet {G : Type*} [AddGroup G] (S : Set G) : Prop :=
  (0 : G) ∉ S ∧ -S = S

/-- Definitional unfolding of `IsSymmetricConnectionSet`. -/
lemma isSymmetricConnectionSet_def {G : Type*} [AddGroup G] (S : Set G) :
    IsSymmetricConnectionSet S ↔ (0 : G) ∉ S ∧ -S = S :=
  Iff.rfl

/-- Negation membership equivalence for a symmetric connection set. -/
lemma IsSymmetricConnectionSet.neg_mem_iff {G : Type*} [AddGroup G] {S : Set G}
    (hS : IsSymmetricConnectionSet S) {s : G} :
    -s ∈ S ↔ s ∈ S := by
  have h1 : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have : -x ∈ -S := Set.neg_mem_neg.mpr hx
    rwa [hS.2] at this
  exact ⟨fun h ↦ neg_neg s ▸ h1 (-s) h, h1 s⟩

/-- In an additive abelian group, two vertices $g, h$ are adjacent in `SimpleGraph.addCayley S`
for a symmetric connection set $S$ if and only if $h - g \in S$. -/
theorem addCayley_adj_iff_sub_mem {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : IsSymmetricConnectionSet S) (g h : G) :
    (addCayley S).Adj g h ↔ h - g ∈ S := by
  rw [addCayley_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rwa [sub_eq_neg_add]
    · have hneg : -(-h + g) ∈ S := hS.neg_mem_iff.mpr h2
      simpa [sub_eq_neg_add, add_comm] using hneg
  · intro hmem
    refine ⟨?_, Or.inl (by rwa [← sub_eq_neg_add])⟩
    rintro rfl
    rw [sub_self] at hmem
    exact hS.1 hmem

/-- The $(g, h)$-entry of the adjacency matrix of `SimpleGraph.addCayley S` over any semiring
$R$ is $1$ if $h - g \in S$ and $0$ otherwise. -/
theorem adjMatrix_addCayley_apply {G R : Type*} [AddCommGroup G] [Semiring R] {S : Set G}
    (hS : IsSymmetricConnectionSet S) [DecidableRel (addCayley S).Adj]
    [DecidablePred (· ∈ S)] (g h : G) :
    (addCayley S).adjMatrix R g h = if h - g ∈ S then 1 else 0 := by
  rw [adjMatrix_apply]
  by_cases hadj : (addCayley S).Adj g h
  · have hmem : h - g ∈ S := (addCayley_adj_iff_sub_mem hS g h).mp hadj
    simp [hadj, hmem]
  · have hmem : h - g ∉ S := fun hm ↦ hadj ((addCayley_adj_iff_sub_mem hS g h).mpr hm)
    simp [hadj, hmem]

/-- For a finite symmetric connection set $S \subseteq G$, `SimpleGraph.addCayley S` is
$|S|$-regular. -/
theorem isRegularOfDegree_addCayley {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] :
    (addCayley (S : Set G)).IsRegularOfDegree S.card := by
  classical
  intro g
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun h _ ↦ h - g) ?_ ?_ ?_
  · intro h hh
    rw [mem_neighborFinset, addCayley_adj_iff_sub_mem hS] at hh
    exact Finset.mem_coe.mp hh
  · intro h₁ _ h₂ _ heq
    exact sub_left_inj.mp heq
  · intro s hs
    refine ⟨g + s, ?_, add_sub_cancel_left g s⟩
    rw [mem_neighborFinset, addCayley_adj_iff_sub_mem hS, add_sub_cancel_left]
    exact Finset.mem_coe.mpr hs

end CayleyGraph

/-! ### Section 2.1: Character Sums and Eigenvalue Bounds -/

section CharacterSums

/-- The **character sum** (Cayley eigenvalue) $\lambda_\chi = \sum_{s \in S} \chi(s)$ associated to
an additive character $\chi : G \to R$ and a finite connection set $S \subseteq G$. -/
def charSum {G R : Type*} [AddMonoid G] [CommSemiring R]
    (S : Finset G) (χ : AddChar G R) : R :=
  ∑ s ∈ S, χ s

/-- Definitional unfolding of `charSum`. -/
lemma charSum_def {G R : Type*} [AddMonoid G] [CommSemiring R]
    (S : Finset G) (χ : AddChar G R) :
    charSum S χ = ∑ s ∈ S, χ s :=
  rfl

/-- Part (i) of Lemma 2.2: for a symmetric connection set $S = -S$, the inverse character
$-\chi$ (sending $g \mapsto \chi(-g)$) has the same character sum as $\chi$. -/
theorem charSum_neg_eq_charSum {G R : Type*} [AddCommGroup G] [CommSemiring R]
    (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G)) (χ : AddChar G R) :
    charSum S (-χ) = charSum S χ := by
  classical
  rw [charSum_def, charSum_def]
  refine Finset.sum_bij (fun s _ ↦ -s) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_coe.mp (hS.neg_mem_iff.mpr (Finset.mem_coe.mpr hs))
  · intro s₁ _ s₂ _ heq
    exact neg_inj.mp heq
  · intro s hs
    refine ⟨-s, ?_, neg_neg s⟩
    exact Finset.mem_coe.mp (hS.neg_mem_iff.mpr (Finset.mem_coe.mpr hs))
  · intro s _
    rfl

/-- Part (ii) of Lemma 2.2: the principal character $\chi_0 = 0$ has character sum $|S|$. -/
@[simp]
theorem charSum_zero_eq_card {G R : Type*} [AddMonoid G] [CommSemiring R]
    (S : Finset G) :
    charSum S (0 : AddChar G R) = (S.card : R) := by
  simp [charSum_def]

/-- Part (iii) of Lemma 2.2: if every character value on $S$ has norm at most $1$ (in particular,
for unitary characters with $\|\chi(s)\| = 1$), then $\|\lambda_\chi\| \le |S|$. -/
theorem norm_charSum_le {G R : Type*} [AddMonoid G] [NormedCommRing R]
    (S : Finset G) (χ : AddChar G R) (hunit : ∀ s ∈ S, ‖χ s‖ ≤ 1) :
    ‖charSum S χ‖ ≤ (S.card : ℝ) := by
  rw [charSum_def]
  calc
    ‖∑ s ∈ S, χ s‖ ≤ ∑ s ∈ S, ‖χ s‖ := norm_sum_le S (fun s ↦ χ s)
    _ ≤ ∑ _s ∈ S, (1 : ℝ) := Finset.sum_le_sum hunit
    _ = (S.card : ℝ) := by simp

end CharacterSums

/-! ### Section 3: The Spectral Algebra, Quotient Presentation, and Semisimplicity -/

section SpectralAlgebra

/-- Definition 3.1: for a finite simple graph $\Gamma$ on $V$ and a field $K$, the **spectral
algebra** $\mathcal{A}_K(\Gamma) = K[A] \subseteq M_V(K)$ is the $K$-subalgebra generated by the
adjacency matrix $A = \Gamma.\mathrm{adjMatrix}\ K$. -/
def spectralAlgebra (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] : Subalgebra K (Matrix V V K) :=
  Algebra.adjoin K ({Γ.adjMatrix K} : Set (Matrix V V K))

/-- Definitional unfolding of `spectralAlgebra`. -/
lemma spectralAlgebra_def (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    spectralAlgebra K Γ = Algebra.adjoin K ({Γ.adjMatrix K} : Set (Matrix V V K)) :=
  rfl

/-- The adjacency matrix lies in `spectralAlgebra K Γ`. -/
lemma adjMatrix_mem_spectralAlgebra (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Γ.adjMatrix K ∈ spectralAlgebra K Γ :=
  Algebra.subset_adjoin (Set.mem_singleton _)

/-- Polynomial evaluation `Polynomial.aeval A` lands inside `spectralAlgebra K Γ`. -/
noncomputable def aevalSpectralAlgebra (K : Type*) [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    K[X] →ₐ[K] spectralAlgebra K Γ :=
  (Polynomial.aeval (Γ.adjMatrix K)).codRestrict (spectralAlgebra K Γ) fun f ↦ by
    rw [spectralAlgebra_def, Algebra.adjoin_singleton_eq_range_aeval]
    exact Set.mem_range_self f

@[simp]
lemma coe_aevalSpectralAlgebra_apply (K : Type*) [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (f : K[X]) :
    ((aevalSpectralAlgebra K Γ f : spectralAlgebra K Γ) : Matrix V V K) =
      Polynomial.aeval (Γ.adjMatrix K) f :=
  rfl

lemma aevalSpectralAlgebra_surjective (K : Type*) [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Function.Surjective (aevalSpectralAlgebra K Γ) := by
  intro y
  have hy : (y : Matrix V V K) ∈ Algebra.adjoin K ({Γ.adjMatrix K} : Set (Matrix V V K)) := y.2
  rw [Algebra.adjoin_singleton_eq_range_aeval K (Γ.adjMatrix K)] at hy
  obtain ⟨f, hf⟩ := hy
  exact ⟨f, Subtype.ext hf⟩

lemma ker_aevalSpectralAlgebra (K : Type*) [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    RingHom.ker (aevalSpectralAlgebra K Γ) = Ideal.span {minpoly K (Γ.adjMatrix K)} := by
  ext f
  rw [RingHom.mem_ker, Subtype.ext_iff, coe_aevalSpectralAlgebra_apply, ZeroMemClass.coe_zero,
    Ideal.mem_span_singleton]
  exact minpoly.dvd_iff.symm

/-- Proposition 3.2 (quotient-ring presentation): polynomial evaluation at the adjacency matrix
$A$ induces a $K$-algebra isomorphism
$$\mathcal{A}_K(\Gamma) \;\simeq_a[K]\; K[X] / (m_{\Gamma, K}).$$ -/
noncomputable def spectralAlgebraEquivQuotientMinpoly (K : Type*) [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    spectralAlgebra K Γ ≃ₐ[K] K[X] ⧸ Ideal.span {minpoly K (Γ.adjMatrix K)} :=
  (AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Ideal.span {minpoly K (Γ.adjMatrix K)})
      (aevalSpectralAlgebra K Γ) fun f hf ↦ by
        rw [← ker_aevalSpectralAlgebra K Γ] at hf
        exact hf)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Submodule.Quotient.induction_on with
      | H f =>
        simp only [Ideal.Quotient.liftₐ_apply, Submodule.Quotient.mk_eq_zero] at hx ⊢
        rw [← ker_aevalSpectralAlgebra K Γ]
        exact hx,
     by
      intro y
      obtain ⟨f, rfl⟩ := aevalSpectralAlgebra_surjective K Γ y
      exact ⟨Ideal.Quotient.mk _ f, rfl⟩⟩).symm

/-- Commutativity of `spectralAlgebra K Γ`. -/
instance instCommRingSpectralAlgebra (K : Type*) [Field K] {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    CommRing (spectralAlgebra K Γ) :=
  { (inferInstance : Ring (spectralAlgebra K Γ)) with
    mul_comm := fun a b ↦ (spectralAlgebraEquivQuotientMinpoly K Γ).injective (by
      rw [map_mul, map_mul, mul_comm]) }

/-- Proposition 3.2 (dimension): $\dim_K \mathcal{A}_K(\Gamma) = \deg m_{\Gamma, K}$. -/
theorem finrank_spectralAlgebra_eq_natDegree_minpoly (K : Type*) [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Module.finrank K (spectralAlgebra K Γ) = (minpoly K (Γ.adjMatrix K)).natDegree := by
  have hint : IsIntegral K (Γ.adjMatrix K) := Algebra.IsIntegral.isIntegral _
  have hm_ne : minpoly K (Γ.adjMatrix K) ≠ 0 := minpoly.ne_zero hint
  rw [(spectralAlgebraEquivQuotientMinpoly K Γ).toLinearEquiv.finrank_eq]
  change Module.finrank K (AdjoinRoot (minpoly K (Γ.adjMatrix K))) = _
  rw [(AdjoinRoot.powerBasis hm_ne).finrank, AdjoinRoot.powerBasis_dim]

/-- Proposition 3.3 (semisimplicity criterion): $\mathcal{A}_K(\Gamma)$ is semisimple if and only
if the minimal polynomial $m_{\Gamma, K}$ is squarefree. -/
theorem isSemisimpleRing_spectralAlgebra_iff_squarefree (K : Type*) [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    IsSemisimpleRing (spectralAlgebra K Γ) ↔ Squarefree (minpoly K (Γ.adjMatrix K)) := by
  set m := minpoly K (Γ.adjMatrix K)
  have hint : IsIntegral K (Γ.adjMatrix K) := Algebra.IsIntegral.isIntegral _
  have hm_ne : m ≠ 0 := minpoly.ne_zero hint
  have hquot_equiv : spectralAlgebra K Γ ≃+* K[X] ⧸ Ideal.span {m} :=
    (spectralAlgebraEquivQuotientMinpoly K Γ).toRingEquiv
  rw [hquot_equiv.isSemisimpleRing_iff]
  have hfin : Module.Finite K (K[X] ⧸ Ideal.span {m}) := by
    rw [← Module.Finite.equiv_iff (spectralAlgebraEquivQuotientMinpoly K Γ).toLinearEquiv]
    infer_instance
  have hart_mod : IsArtinian K (K[X] ⧸ Ideal.span {m}) := isArtinian_of_tower K inferInstance
  have hart : IsArtinianRing (K[X] ⧸ Ideal.span {m}) := isArtinian_of_tower K hart_mod
  constructor
  · intro hss d hd
    obtain ⟨q, hq⟩ := hd
    have hq_ne : q ≠ 0 := fun hq0 ↦ hm_ne (by simp [hq, hq0])
    have hd_ne : d ≠ 0 := fun hd0 ↦ hm_ne (by simp [hq, hd0])
    set u : K[X] ⧸ Ideal.span {m} := Ideal.Quotient.mk _ (d * q)
    have hu2 : u ^ 2 = 0 := by
      rw [sq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨q, by rw [hq]; ring⟩
    have hu_jac : u ∈ Ring.jacobson (K[X] ⧸ Ideal.span {m}) := by
      rw [Ring.mem_jacobson_iff]
      intro y
      refine isUnit_iff_exists_inv.mpr ⟨1 - u * y, ?_⟩
      calc
        (u * y + 1) * (1 - u * y) = 1 - u ^ 2 * y ^ 2 := by ring
        _ = 1 := by rw [hu2, zero_mul, sub_zero]
    rw [IsArtinianRing.isSemisimpleRing_iff_jacobson.mp hss, Submodule.mem_bot] at hu_jac
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hu_jac
    obtain ⟨r, hr⟩ := hu_jac
    have h2 : (d * r) * (d * q) = 1 * (d * q) := by
      calc
        (d * r) * (d * q) = (d * d * q) * r := by ring
        _ = m * r := by rw [hq]
        _ = d * q := hr.symm
        _ = 1 * (d * q) := (one_mul _).symm
    have hr1 : d * r = 1 := mul_right_cancel₀ (mul_ne_zero hd_ne hq_ne) h2
    exact isUnit_iff_exists_inv.mpr ⟨r, hr1⟩
  · intro hsq
    have hsq_pow : ∀ {g f : K[X]} {n : ℕ}, g ≠ 0 → Squarefree g → g ∣ f ^ n → g ∣ f := by
      intro g
      induction g using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro _ _ hg0; exact (hg0 rfl).elim
      | h₂ u hu => intro f _ _ _ _; exact hu.dvd
      | h₃ g' p hg'_ne hp_prime ih =>
        intro f n _ hsq_gp hdvd
        have hp_not_dvd_g' : ¬ p ∣ g' := fun hpg' ↦
          hp_prime.not_isUnit (hsq_gp p (mul_dvd_mul_left p hpg'))
        have hsq_g' : Squarefree g' := fun d hd ↦ hsq_gp d (dvd_mul_of_dvd_right hd p)
        have hp_dvd_f : p ∣ f := hp_prime.dvd_of_dvd_pow (dvd_of_mul_right_dvd hdvd)
        obtain ⟨k, rfl⟩ := hp_dvd_f
        have hcop : IsCoprime p g' := (hp_prime.irreducible.coprime_iff_not_dvd).mpr hp_not_dvd_g'
        have hg'_dvd_pk_kn : g' ∣ p ^ n * k ^ n := by
          have h1 : p * g' ∣ p * (p ^ (n - 1) * k ^ n) := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · simp only [pow_zero] at hdvd
              exact (hp_prime.not_isUnit (isUnit_of_mul_isUnit_left (isUnit_of_dvd_one hdvd))).elim
            · have hpow : (p * k) ^ n = p * (p ^ (n - 1) * k ^ n) := by
                rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn_pos]
              rwa [hpow] at hdvd
          exact dvd_trans ((mul_dvd_mul_iff_left hp_prime.ne_zero).mp h1)
            (mul_dvd_mul_right (pow_dvd_pow p (Nat.sub_le n 1)) _)
        have hg'_dvd_kn : g' ∣ k ^ n := (hcop.symm.pow_right).dvd_of_dvd_mul_left hg'_dvd_pk_kn
        exact mul_dvd_mul_left p (ih hg'_ne hsq_g' hg'_dvd_kn)
    have hred : IsReduced (K[X] ⧸ Ideal.span {m}) := by
      refine ⟨fun x hx ↦ ?_⟩
      induction x using Submodule.Quotient.induction_on with
      | H f =>
        obtain ⟨n, hn⟩ := hx
        change Ideal.Quotient.mk (Ideal.span {m}) f ^ n = 0 at hn
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hn
        change Ideal.Quotient.mk (Ideal.span {m}) f = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hsq_pow hm_ne hsq hn
    exact @IsArtinianRing.isSemisimpleRing_of_isReduced (K[X] ⧸ Ideal.span {m})
      inferInstance hart hred

end SpectralAlgebra

end Papers.arxiv_2609_09222
