module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.WeightedGraphMixing
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Weighted Cayley Networks of Finite Abelian Groups and Character Eigenfunctions

Formalization of Subsection 2.4 of Cadavid, Hoyos, Jorgenson,
Smajlović, and Vélez (`arXiv:2601.02518v1`): weighted Cayley graphs `Cay(G, S, α)` of a finite
abelian group `G` modeled as `ElectricalNetwork.ResistorNetwork G`, regularity of degree
`d = ∑_{s ∈ S} α(s)`, character diagonalization of the adjacency, walk, half-lazy, and
probabilistic Laplacian matrices via additive characters `χ : AddChar G ℂ`, and a concrete
non-degenerate witness `cycle3CayleyNetwork` on `ZMod 3`.

## Main declarations

- `Papers.arxiv_2601_02518.weightedCayleyNetwork`: weighted Cayley resistor network
  $\mathrm{Cay}(G, S, \alpha)$ on `G` with symmetric loopless generator set `S` and symmetric
  positive weights `α`.
- `Papers.arxiv_2601_02518.weightedCayleyNetwork_supportGraph_adj`,
  `Papers.arxiv_2601_02518.weightedCayleyNetwork_degree`,
  `Papers.arxiv_2601_02518.weightedCayleyNetwork_isRegular`: adjacency characterization and
  $d$-regularity with $d = \sum_{s \in S} \alpha(s)$.
- `Papers.arxiv_2601_02518.cayleyEigenvalue`: character eigenvalue
  $\eta(\chi) = \sum_{s \in S} \alpha(s) \chi(s)$.
- `Papers.arxiv_2601_02518.weightedCayleyNetwork_adjMatrix_mulVec_addChar`,
  `Papers.arxiv_2601_02518.weightedCayleyNetwork_walkMatrix_mulVec_addChar`,
  `Papers.arxiv_2601_02518.weightedCayleyNetwork_halfLazyMatrix_mulVec_addChar`,
  `Papers.arxiv_2601_02518.weightedCayleyNetwork_probLaplacian_mulVec_addChar`: additive
  characters as simultaneous eigenfunctions of $A_X$, $P$, $W$, and $\Delta$.
- `Papers.arxiv_2601_02518.cycle3CayleyNetwork`,
  `Papers.arxiv_2601_02518.cycle3CayleyNetwork_isRegular`,
  `Papers.arxiv_2601_02518.cycle3CayleyNetwork_connected`,
  `Papers.arxiv_2601_02518.cycle3CayleyNetwork_mixing_witness`: concrete $2$-regular connected
  witness on $\mathbb{Z}/3\mathbb{Z}$.

## Source correspondence

Corresponds to Subsection 2.4 of `main_Jan1_PH_final.tex`
(`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open scoped BigOperators Matrix
open ElectricalNetwork Finset Matrix ProbabilityTheory

/-! ### Weighted Cayley resistor networks -/

section WeightedCayley

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The weighted Cayley network $\mathrm{Cay}(G, S, \alpha)$ on a finite abelian group $G$ for a
symmetric loopless finite subset $S \subseteq G$ ($0 \notin S$, $s \in S \Rightarrow -s \in S$)
and a symmetric positive weight function $\alpha : G \to \mathbb{R}$ on $S$. -/
def weightedCayleyNetwork (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s) :
    ResistorNetwork G where
  conductance x y := if x - y ∈ S then α (x - y) else 0
  conductance_nonneg x y := by
    split_ifs with h
    · exact (hα_pos (x - y) h).le
    · exact le_rfl
  conductance_symm x y := by
    by_cases h : x - y ∈ S
    · have h' : y - x ∈ S := by
        simpa [neg_sub] using hS_symm (x - y) h
      have hα : α (y - x) = α (x - y) := by
        simpa [neg_sub] using hα_symm (x - y) h
      simp [h, h', hα]
    · have h' : y - x ∉ S := by
        intro hyx
        apply h
        simpa [neg_sub] using hS_symm (y - x) hyx
      simp [h, h']
  conductance_self x := by simp [h0]

/-- Unfolding formula for `weightedCayleyNetwork`. -/
lemma weightedCayleyNetwork_def (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s) :
    weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm =
      { conductance := fun x y ↦ if x - y ∈ S then α (x - y) else 0
        conductance_nonneg := fun x y ↦ by
          split_ifs with h
          · exact (hα_pos (x - y) h).le
          · exact le_rfl
        conductance_symm := fun x y ↦ by
          by_cases h : x - y ∈ S
          · have h' : y - x ∈ S := by simpa [neg_sub] using hS_symm (x - y) h
            have hα : α (y - x) = α (x - y) := by simpa [neg_sub] using hα_symm (x - y) h
            simp [h, h', hα]
          · have h' : y - x ∉ S := fun hyx ↦ h (by simpa [neg_sub] using hS_symm (y - x) hyx)
            simp [h, h']
        conductance_self := fun x ↦ by simp [h0] } := by
  unfold weightedCayleyNetwork; rfl

/-- Entrywise conductance formula for `weightedCayleyNetwork`. -/
@[simp, grind =]
lemma weightedCayleyNetwork_conductance (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s) (x y : G) :
    (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm).conductance x y =
      if x - y ∈ S then α (x - y) else 0 := by
  unfold weightedCayleyNetwork; rfl

/-- Adjacency characterization for the support graph of `weightedCayleyNetwork`:
`x` and `y` are adjacent iff `x - y ∈ S`. -/
lemma weightedCayleyNetwork_supportGraph_adj (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s) (x y : G) :
    (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm).supportGraph.Adj x y ↔
      x - y ∈ S := by
  simp only [ResistorNetwork.supportGraph_adj, weightedCayleyNetwork_conductance]
  split_ifs with h
  · exact iff_of_true (hα_pos _ h) h
  · exact iff_of_false (lt_irrefl 0) h

/-- Every vertex of $\mathrm{Cay}(G, S, \alpha)$ has weighted degree $\sum_{s \in S} \alpha(s)$. -/
lemma weightedCayleyNetwork_degree [Fintype G] (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s) (x : G) :
    degree (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) x = ∑ s ∈ S, α s := by
  rw [degree_def]
  simp only [weightedCayleyNetwork_conductance]
  have hbij : ∑ y : G, (if x - y ∈ S then α (x - y) else 0) =
      ∑ s : G, (if s ∈ S then α s else 0) :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  rw [hbij, Finset.sum_ite_mem, Finset.univ_inter]

/-- The weighted Cayley network $\mathrm{Cay}(G, S, \alpha)$ is regular of degree
$d = \sum_{s \in S} \alpha(s)$. -/
theorem weightedCayleyNetwork_isRegular [Fintype G] (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s) :
    IsRegular (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) (∑ s ∈ S, α s) :=
  (isRegular_iff _ _).mpr fun x ↦
    weightedCayleyNetwork_degree S α hS_symm h0 hα_pos hα_symm x

end WeightedCayley

/-! ### Character eigenfunctions and eigenvalues -/

/-- The Cayley-graph character eigenvalue $\eta(\chi) = \sum_{s \in S} \alpha(s) \chi(s)$
associated to an additive character $\chi : G \to \mathbb{C}$. -/
def cayleyEigenvalue {G : Type*} [AddCommGroup G]
    (S : Finset G) (α : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  ∑ s ∈ S, (α s : ℂ) * χ s

/-- Unfolding formula for `cayleyEigenvalue`. -/
lemma cayleyEigenvalue_def {G : Type*} [AddCommGroup G]
    (S : Finset G) (α : G → ℝ) (χ : AddChar G ℂ) :
    cayleyEigenvalue S α χ = ∑ s ∈ S, (α s : ℂ) * χ s := by
  unfold cayleyEigenvalue; rfl

/-- At the trivial additive character $\chi = 0$, the Cayley eigenvalue equals the total generator
weight $\sum_{s \in S} \alpha(s)$. -/
@[simp]
lemma cayleyEigenvalue_zero {G : Type*} [AddCommGroup G] (S : Finset G) (α : G → ℝ) :
    cayleyEigenvalue S α (0 : AddChar G ℂ) = ((∑ s ∈ S, α s : ℝ) : ℂ) := by
  simp [cayleyEigenvalue_def]

section WeightedCayleySpectrum

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Every additive character $\chi$ of a finite abelian group $G$ is an eigenvector of the
complexified adjacency matrix of $\mathrm{Cay}(G, S, \alpha)$ with eigenvalue
$\eta(\chi) = \sum_{s \in S} \alpha(s) \chi(s)$. -/
theorem weightedCayleyNetwork_adjMatrix_mulVec_addChar [Fintype G] (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s)
    (χ : AddChar G ℂ) :
    ((adjMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm)).map Complex.ofReal) *ᵥ
        (fun x ↦ χ x) =
      cayleyEigenvalue S α χ • (fun x ↦ χ x) := by
  ext x
  simp only [mulVec, dotProduct, Matrix.map_apply, adjMatrix_apply,
    weightedCayleyNetwork_conductance, Pi.smul_apply, smul_eq_mul, cayleyEigenvalue_def]
  have hbij :
      ∑ y : G, (↑(if x - y ∈ S then α (x - y) else 0) : ℂ) * χ y =
        ∑ s : G, (↑(if s ∈ S then α s else 0) : ℂ) * χ (x - s) := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
    simp [Equiv.subLeft_apply]
  rw [hbij]
  have hite :
      ∑ s : G, (↑(if s ∈ S then α s else 0) : ℂ) * χ (x - s) =
        ∑ s ∈ S, (α s : ℂ) * χ (x - s) := by
    calc
      ∑ s : G, (↑(if s ∈ S then α s else 0) : ℂ) * χ (x - s)
        = ∑ s : G, if s ∈ S then (α s : ℂ) * χ (x - s) else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ s ∈ S, (α s : ℂ) * χ (x - s) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hite]
  have hneg :
      ∑ s ∈ S, (α s : ℂ) * χ (x - s) = ∑ s ∈ S, (α s : ℂ) * χ (x + s) := by
    refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hS_symm s hs)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun s hs ↦ ⟨-s, hS_symm s hs, neg_neg s⟩)
      (fun s hs ↦ ?_)
    rw [hα_symm s hs, ← sub_eq_add_neg]
  rw [hneg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [χ.map_add_eq_mul]
  ring

/-- Every additive character $\chi$ of a finite abelian group $G$ is an eigenvector of the
complexified simple walk matrix $P = d^{-1} A_X$ of $\mathrm{Cay}(G, S, \alpha)$ with eigenvalue
$\eta(\chi) / d$. -/
theorem weightedCayleyNetwork_walkMatrix_mulVec_addChar [Fintype G] (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s)
    (d : ℝ) (χ : AddChar G ℂ) :
    ((walkMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) d).map Complex.ofReal) *ᵥ
        (fun x ↦ χ x) =
      (cayleyEigenvalue S α χ / (d : ℂ)) • (fun x ↦ χ x) := by
  have hadj := weightedCayleyNetwork_adjMatrix_mulVec_addChar S α hS_symm h0 hα_pos hα_symm χ
  have hP_map :
      (walkMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) d).map Complex.ofReal =
        (d : ℂ)⁻¹ •
          ((adjMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm)).map
            Complex.ofReal) := by
    ext x y
    simp [walkMatrix_apply]
    split_ifs <;> simp
  rw [hP_map, Matrix.smul_mulVec, hadj]
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Every additive character $\chi$ of a finite abelian group $G$ is an eigenvector of the
complexified half-lazy walk matrix $W = \frac{1}{2}(I + P)$ of $\mathrm{Cay}(G, S, \alpha)$ with
eigenvalue $\frac{1}{2}(1 + \eta(\chi) / d)$ whenever $d \ne 0$. -/
theorem weightedCayleyNetwork_halfLazyMatrix_mulVec_addChar [Fintype G] (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s)
    {d : ℝ} (hd : d ≠ 0) (χ : AddChar G ℂ) :
    ((halfLazyMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) d).map
        Complex.ofReal) *ᵥ (fun x ↦ χ x) =
      ((1 / 2 : ℂ) * (1 + cayleyEigenvalue S α χ / (d : ℂ))) • (fun x ↦ χ x) := by
  have hadj := weightedCayleyNetwork_adjMatrix_mulVec_addChar S α hS_symm h0 hα_pos hα_symm χ
  have hW_map :
      (halfLazyMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) d).map Complex.ofReal =
        (1 / 2 : ℂ) • (1 + (d : ℂ)⁻¹ •
          ((adjMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm)).map
            Complex.ofReal)) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [halfLazyMatrix_apply, h0]
    · simp only [Matrix.map_apply, halfLazyMatrix_apply, hxy, ↓reduceIte, zero_add,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hxy, adjMatrix_apply,
        weightedCayleyNetwork_conductance, smul_eq_mul]
      split_ifs <;> simp
  rw [hW_map, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hadj]
  ext x
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Every additive character $\chi$ of a finite abelian group $G$ is an eigenvector of the
complexified probabilistic Laplacian $\Delta = W - I$ of $\mathrm{Cay}(G, S, \alpha)$ with
eigenvalue $\frac{1}{2}(\eta(\chi) / d - 1)$ whenever $d \ne 0$. -/
theorem weightedCayleyNetwork_probLaplacian_mulVec_addChar [Fintype G] (S : Finset G) (α : G → ℝ)
    (hS_symm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : G) ∉ S)
    (hα_pos : ∀ s ∈ S, 0 < α s) (hα_symm : ∀ s ∈ S, α (-s) = α s)
    {d : ℝ} (hd : d ≠ 0) (χ : AddChar G ℂ) :
    ((probLaplacian (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) d).map
        Complex.ofReal) *ᵥ (fun x ↦ χ x) =
      ((1 / 2 : ℂ) * (cayleyEigenvalue S α χ / (d : ℂ) - 1)) • (fun x ↦ χ x) := by
  have hW := weightedCayleyNetwork_halfLazyMatrix_mulVec_addChar S α hS_symm h0 hα_pos hα_symm hd χ
  have hΔ_map :
      (probLaplacian (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) d).map Complex.ofReal =
        (halfLazyMatrix (weightedCayleyNetwork S α hS_symm h0 hα_pos hα_symm) d).map
          Complex.ofReal - 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [probLaplacian_apply]
    · simp [probLaplacian_apply, hxy]
  rw [hΔ_map, Matrix.sub_mulVec, Matrix.one_mulVec, hW]
  ext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end WeightedCayleySpectrum

/-! ### Concrete intended-domain witness -/

section Witness

/-- Concrete weighted Cayley network on $\mathbb{Z}/3\mathbb{Z}$ with generating set $\{1, 2\}$
and unit weights $\alpha \equiv 1$, witnessing joint satisfaction of all hypotheses of the
spectral-gap mixing bound. -/
def cycle3CayleyNetwork : ResistorNetwork (ZMod 3) :=
  weightedCayleyNetwork ({1, 2} : Finset (ZMod 3)) (fun _ ↦ (1 : ℝ))
    (by decide) (by decide) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ rfl)

/-- Unfolding formula for `cycle3CayleyNetwork`. -/
lemma cycle3CayleyNetwork_def :
    cycle3CayleyNetwork =
      weightedCayleyNetwork ({1, 2} : Finset (ZMod 3)) (fun _ ↦ (1 : ℝ))
        (by decide) (by decide) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ rfl) := by
  unfold cycle3CayleyNetwork; rfl

/-- `cycle3CayleyNetwork` is $2$-regular. -/
lemma cycle3CayleyNetwork_isRegular : IsRegular cycle3CayleyNetwork 2 := by
  have h := weightedCayleyNetwork_isRegular ({1, 2} : Finset (ZMod 3)) (fun _ ↦ (1 : ℝ))
    (by decide) (by decide) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ rfl)
  have hsum : ∑ s ∈ ({1, 2} : Finset (ZMod 3)), (1 : ℝ) = 2 := by
    have hne : (1 : ZMod 3) ≠ 2 := by decide
    rw [Finset.sum_pair hne]
    norm_num
  simpa [cycle3CayleyNetwork_def, hsum] using h

/-- `cycle3CayleyNetwork` is connected. -/
lemma cycle3CayleyNetwork_connected : cycle3CayleyNetwork.Connected := by
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl x
  · have hmem : x - y ∈ ({1, 2} : Finset (ZMod 3)) := by
      revert x y hxy; decide
    have hadj : cycle3CayleyNetwork.supportGraph.Adj x y := by
      rw [cycle3CayleyNetwork_def, weightedCayleyNetwork_supportGraph_adj]
      exact hmem
    exact hadj.reachable

/-- Joint intended-domain witness: on `cycle3CayleyNetwork`, the spectral-gap mixing bound applies
with $d = 2$, $0 \le \lambda_1 < 1$, and initial point mass $\delta_0$ at $0 \in \mathbb{Z}/3$. -/
theorem cycle3CayleyNetwork_mixing_witness (x : ZMod 3) (n : ℕ) :
    secondEigenvalue cycle3CayleyNetwork 2 ∈ Set.Ico (0 : ℝ) 1 ∧
      |heatKernel cycle3CayleyNetwork 2 (Pi.single (0 : ZMod 3) (1 : ℝ)) n x - (3 : ℝ)⁻¹| ≤
        (secondEigenvalue cycle3CayleyNetwork 2) ^ n := by
  have hreg := cycle3CayleyNetwork_isRegular
  have hconn := cycle3CayleyNetwork_connected
  have hd : (0 : ℝ) < 2 := by norm_num
  have hp₀ : IsProbDist (Pi.single (0 : ZMod 3) (1 : ℝ)) := isProbDist_pi_single 0
  refine ⟨secondEigenvalue_mem_Ico cycle3CayleyNetwork hreg hd, ?_⟩
  have hmix := abs_heatKernel_sub_inv_card_le cycle3CayleyNetwork hconn hreg hd hp₀ x n
  simpa [ZMod.card] using hmix

end Witness

end Papers.arxiv_2601_02518
