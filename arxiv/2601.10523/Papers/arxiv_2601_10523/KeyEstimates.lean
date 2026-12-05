module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Liu, "Some Eigenvalue Inequalities
   for the Schrödinger Operator on Integer Lattices", arXiv:2601.10523 (v1, 2026-01-15),
   https://arxiv.org/abs/2601.10523. Original paper copyright (c) 2026 Wentao Liu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10523.SchrodingerSpectrum

/-!
# Trial Function Identities and Key Estimates for Lattice Schrödinger Eigenvalues

This module establishes the intermediate identities and estimates from Section 3 of Wentao Liu,
*"Some Eigenvalue Inequalities for the Schrödinger Operator on Integer Lattices"*
(`arXiv:2601.10523v1`):

- Fourier coefficients $a_{ij} = \sum_{x \in \Omega} g(x) u_i(x) u_j(x) \rho(x) d_x$ and
  carré du champ coefficients $b_{ij} = \sum_{x \in \Omega} u_j(x) \Gamma(g, u_i)(x) d_x$,
  together with the identity $2 b_{ij} = (\lambda_i - \lambda_j) a_{ij}$ for harmonic $g$.
- Orthogonalized trial functions $\phi_i = g u_i - \sum_{j=1}^k a_{ij} u_j$, their Rayleigh
  quotient estimate, the numerator expansion involving the edge-gradient correction
  $I_g(u_i) = \frac{1}{4}\sum_{x, y} \mu_{xy} (g(y) - g(x))^2 (u_i(y) - u_i(x))^2$, and the
  Cauchy–Schwarz/Bessel bound.
- The two fundamental single-mode Yang/Hile–Protter estimates `yang_key_estimate_one` and
  `yang_key_estimate_two`, as well as the coordinate bounds `sum_eigenfunction_sq_ge` and
  `sum_gradCorrection_coordFun_le`.

## Main declarations

- `Papers.arxiv_2601_10523.fourierCoeff`, `Papers.arxiv_2601_10523.gradCoeff`,
  `Papers.arxiv_2601_10523.two_mul_gradCoeff_eq`: spectral commutator identity
  $2 b_{ij} = (\lambda_i - \lambda_j) a_{ij}$.
- `Papers.arxiv_2601_10523.trialFun`,
  `Papers.arxiv_2601_10523.inner_trialFun_eigenfunction_eq_zero`,
  `Papers.arxiv_2601_10523.rayleigh_trialFun_ineq`: orthogonalized trial functions and
  Rayleigh quotient bound.
- `Papers.arxiv_2601_10523.gradCorrection`,
  `Papers.arxiv_2601_10523.numerator_eq_of_harmonic_sq`,
  `Papers.arxiv_2601_10523.numerator_sq_le`: numerator identity and Cauchy–Schwarz/Bessel
  bound.
- `Papers.arxiv_2601_10523.yang_key_estimate_one`,
  `Papers.arxiv_2601_10523.yang_key_estimate_two`: fundamental estimates (3.13) and (3.17).
- `Papers.arxiv_2601_10523.sum_eigenfunction_sq_ge`,
  `Papers.arxiv_2601_10523.sum_gradCorrection_coordFun_le`: normalization and coordinate energy
  bounds (3.9).

## Source correspondence

- `On_Schodinger_Equation.tex`:
  - Section 3 Proposition (`two_mul_gradCoeff_eq`)
  - Section 3, eq. (3.5)–(3.13) (`rayleigh_trialFun_ineq`, `numerator_eq_of_harmonic_sq`,
    `sum_eigenfunction_sq_ge`, `sum_gradCorrection_coordFun_le`, `numerator_sq_le`,
    `yang_key_estimate_one`)
  - Section 3, eq. (3.16)–(3.17) (`yang_key_estimate_two`)

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2601_10523

/-! ### Fourier and Carré du Champ Coefficients for Harmonic Test Functions -/

section TrialCoefficients

/-- The weighted inner-product coefficient
$a_{ij}(g) = \sum_{x \in \Omega} g(x) u_i(x) u_j(x) \rho(x) (2n)$. -/
noncomputable def fourierCoeff {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (i j : Fin Ω.card) : ℝ :=
  ∑ x ∈ Ω, g x *
    latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i) x *
    latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ j) x *
    ρ x * (2 * (n : ℝ))

/-- Definitional unfolding of `fourierCoeff`. -/
lemma fourierCoeff_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (i j : Fin Ω.card) :
    fourierCoeff Ω V ρ hn hρ g i j =
      ∑ x ∈ Ω, g x *
        latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i) x *
        latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ j) x *
        ρ x * (2 * (n : ℝ)) := rfl

/-- Symmetry of the Fourier coefficients: $a_{ij}(g) = a_{ji}(g)$. -/
lemma fourierCoeff_comm {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (i j : Fin Ω.card) :
    fourierCoeff Ω V ρ hn hρ g i j = fourierCoeff Ω V ρ hn hρ g j i := by
  rw [fourierCoeff_def, fourierCoeff_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- The carré du champ pairing coefficient
$b_{ij}(g) = \sum_{x \in \Omega} u_j(x) \Gamma(g, u_i)(x) (2n)$. -/
noncomputable def gradCoeff {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (i j : Fin Ω.card) : ℝ :=
  ∑ x ∈ Ω,
    latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ j) x *
    carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
      (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x *
    (2 * (n : ℝ))

/-- Definitional unfolding of `gradCoeff`. -/
lemma gradCoeff_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (i j : Fin Ω.card) :
    gradCoeff Ω V ρ hn hρ g i j =
      ∑ x ∈ Ω,
        latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ j) x *
        carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x *
        (2 * (n : ℝ)) := rfl

/-- Spectral commutator identity for any harmonic function $g$ ($\Delta g = 0$):
$2 b_{ij}(g) = (\lambda_i - \lambda_j) a_{ij}(g)$. -/
theorem two_mul_gradCoeff_eq {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ)
    (hg : ∀ x : Fin n → ℤ, graphLaplacian (SimpleGraph.intLatticeGraph n) g x = 0)
    (i j : Fin Ω.card) :
    2 * gradCoeff Ω V ρ hn hρ g i j =
      (schrodingerEigenvalue Ω V ρ hn hρ i - schrodingerEigenvalue Ω V ρ hn hρ j) *
        fourierCoeff Ω V ρ hn hρ g i j := by
  set G := SimpleGraph.intLatticeGraph n
  set B := closedNeighborFinset G Ω
  set ui := latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)
  set uj := latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ j)
  set li := schrodingerEigenvalue Ω V ρ hn hρ i
  set lj := schrodingerEigenvalue Ω V ρ hn hρ j
  have hlj :
      lj * fourierCoeff Ω V ρ hn hρ g i j =
        (∑ x ∈ Ω, (-graphLaplacian G uj x) * (g x * ui x) * (G.degree x : ℝ)) +
          ∑ x ∈ Ω, V x * g x * ui x * uj x * (2 * (n : ℝ)) := by
    rw [fourierCoeff_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have heig := schrodingerEigenfunction_eq Ω V ρ hn hρ j hx
    rw [SimpleGraph.intLatticeGraph_degree]
    push_cast
    calc lj * (g x * ui x * uj x * ρ x * (2 * (n : ℝ)))
        = g x * ui x * (lj * ρ x * uj x) * (2 * (n : ℝ)) := by ring
      _ = g x * ui x * (-graphLaplacian G uj x + V x * uj x) * (2 * (n : ℝ)) := by rw [heig]
      _ = (-graphLaplacian G uj x) * (g x * ui x) * (2 * (n : ℝ)) +
            V x * g x * ui x * uj x * (2 * (n : ℝ)) := by ring
  have hgreen :
      (∑ x ∈ Ω, (-graphLaplacian G uj x) * (g x * ui x) * (G.degree x : ℝ)) =
        ∑ x ∈ Ω, (-graphLaplacian G (fun v ↦ g v * ui v) x) * uj x * (G.degree x : ℝ) := by
    have hsupp1 : ∀ x ∉ Ω,
        (-graphLaplacian G uj x) * (g x * ui x) * (G.degree x : ℝ) = 0 := by
      intro x hx
      have hui0 : ui x = 0 := latticeZeroExt_notMem _ hx
      simp [hui0]
    have hsupp2 : ∀ x ∉ Ω,
        (-graphLaplacian G (fun v ↦ g v * ui v) x) * uj x * (G.degree x : ℝ) = 0 := by
      intro x hx
      have huj0 : uj x = 0 := latticeZeroExt_notMem _ hx
      simp [huj0]
    rw [← sum_closedNeighborFinset_eq_sum_omega Ω hsupp1,
      ← sum_closedNeighborFinset_eq_sum_omega Ω hsupp2]
    have hgf := greens_formula_finset G
      (fun x hx ↦ latticeZeroExt_notMem (schrodingerEigenfunction Ω V ρ hn hρ j) hx)
      (g := fun v ↦ g v * ui v)
    have h1 :
        (∑ x ∈ B, (-graphLaplacian G uj x) * (g x * ui x) * (G.degree x : ℝ)) =
          -(∑ x ∈ B, graphLaplacian G uj x * (g x * ui x) * (G.degree x : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have h2 :
        (∑ x ∈ B, (-graphLaplacian G (fun v ↦ g v * ui v) x) * uj x * (G.degree x : ℝ)) =
          -(∑ x ∈ B, graphLaplacian G (fun v ↦ g v * ui v) x * uj x * (G.degree x : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [h1, h2]
    congr 1
    exact hgf.1.trans hgf.2
  have hleib :
      (∑ x ∈ Ω, (-graphLaplacian G (fun v ↦ g v * ui v) x) * uj x * (G.degree x : ℝ)) =
        (∑ x ∈ Ω, g x * (-graphLaplacian G ui x) * uj x * (2 * (n : ℝ))) -
          2 * gradCoeff Ω V ρ hn hρ g i j := by
    rw [gradCoeff_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [graphLaplacian_mul_eq G g ui x, hg x, SimpleGraph.intLatticeGraph_degree]
    push_cast
    ring
  have hli :
      li * fourierCoeff Ω V ρ hn hρ g i j =
        (∑ x ∈ Ω, g x * (-graphLaplacian G ui x) * uj x * (2 * (n : ℝ))) +
          ∑ x ∈ Ω, V x * g x * ui x * uj x * (2 * (n : ℝ)) := by
    rw [fourierCoeff_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have heig := schrodingerEigenfunction_eq Ω V ρ hn hρ i hx
    calc li * (g x * ui x * uj x * ρ x * (2 * (n : ℝ)))
        = g x * (li * ρ x * ui x) * uj x * (2 * (n : ℝ)) := by ring
      _ = g x * (-graphLaplacian G ui x + V x * ui x) * uj x * (2 * (n : ℝ)) := by rw [heig]
      _ = g x * (-graphLaplacian G ui x) * uj x * (2 * (n : ℝ)) +
            V x * g x * ui x * uj x * (2 * (n : ℝ)) := by ring
  linarith

end TrialCoefficients

/-! ### Orthogonalized Trial Functions and Rayleigh Quotient Estimate -/

section TrialFunctions

/-- The orthogonalized trial function
$\phi_i = g u_i - \sum_{j=0}^{k-1} a_{ij}(g) u_j$ in `WeightedLatticeL2 Ω ρ hn hρ`. -/
noncomputable def trialFun {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (k : ℕ) (hk : k ≤ Ω.card) (i : Fin k) :
    WeightedLatticeL2 Ω ρ hn hρ :=
  weightedLatticeL2OfFun Ω ρ hn hρ fun x : Ω ↦
    g x.1 * schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩ x -
      ∑ j : Fin k,
        fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
          schrodingerEigenfunction Ω V ρ hn hρ ⟨j.1, by omega⟩ x

/-- Definitional unfolding of `trialFun`. -/
lemma trialFun_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (k : ℕ) (hk : k ≤ Ω.card) (i : Fin k) :
    trialFun Ω V ρ hn hρ g k hk i =
      weightedLatticeL2OfFun Ω ρ hn hρ fun x : Ω ↦
        g x.1 * schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩ x -
          ∑ j : Fin k,
            fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
              schrodingerEigenfunction Ω V ρ hn hρ ⟨j.1, by omega⟩ x := rfl

@[simp]
lemma trialFun_apply {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (k : ℕ) (hk : k ≤ Ω.card) (i : Fin k) (x : Ω) :
    trialFun Ω V ρ hn hρ g k hk i x =
      g x.1 * schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩ x -
        ∑ j : Fin k,
          fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
            schrodingerEigenfunction Ω V ρ hn hρ ⟨j.1, by omega⟩ x := by
  rw [trialFun_def, weightedLatticeL2OfFun_apply]

/-- Pointwise formula for the zero extension of `trialFun` on all of $\mathbb{Z}^n$. -/
lemma latticeZeroExt_trialFun {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (k : ℕ) (hk : k ≤ Ω.card) (i : Fin k) (x : Fin n → ℤ) :
    latticeZeroExt Ω (trialFun Ω V ρ hn hρ g k hk i) x =
      g x * latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x -
        ∑ j : Fin k,
          fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
            latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨j.1, by omega⟩) x := by
  by_cases hx : x ∈ Ω
  · simp [hx]
  · simp [hx]

/-- Orthogonality of `trialFun Ω V ρ hn hρ g k hk i` to the first `k` eigenfunctions `{u_j}`. -/
theorem inner_trialFun_eigenfunction_eq_zero {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (k : ℕ) (hk : k ≤ Ω.card) (i m : Fin k) :
    ⟪trialFun Ω V ρ hn hρ g k hk i,
      schrodingerEigenfunction Ω V ρ hn hρ ⟨m.1, by omega⟩⟫_ℝ = 0 := by
  set u := schrodingerEigenfunction Ω V ρ hn hρ
  set i₀ : Fin Ω.card := ⟨i.1, by omega⟩
  set m₀ : Fin Ω.card := ⟨m.1, by omega⟩
  have horth := orthonormal_schrodingerEigenfunction Ω V ρ hn hρ
  rw [weightedLatticeL2_inner_eq_sum_omega]
  have hsplit :
      (∑ x ∈ Ω, latticeZeroExt Ω (trialFun Ω V ρ hn hρ g k hk i) x *
          latticeZeroExt Ω (u m₀) x * ρ x * (2 * (n : ℝ))) =
        fourierCoeff Ω V ρ hn hρ g i₀ m₀ -
          ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            ⟪u ⟨j.1, by omega⟩, u m₀⟫_ℝ := by
    rw [fourierCoeff_def]
    have hinner_j : ∀ j : Fin k,
        fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
          ⟪u ⟨j.1, by omega⟩, u m₀⟫_ℝ =
          ∑ x ∈ Ω, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            (latticeZeroExt Ω (u ⟨j.1, by omega⟩) x *
              latticeZeroExt Ω (u m₀) x * ρ x * (2 * (n : ℝ))) := by
      intro j
      rw [weightedLatticeL2_inner_eq_sum_omega, Finset.mul_sum]
    simp_rw [hinner_j]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [latticeZeroExt_trialFun, sub_mul, sub_mul, sub_mul,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u, i₀, m₀]
    ring
  rw [hsplit]
  have hsum_m :
      (∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
          ⟪u ⟨j.1, by omega⟩, u m₀⟫_ℝ) =
        fourierCoeff Ω V ρ hn hρ g i₀ m₀ := by
    rw [Finset.sum_eq_single m]
    · have hnorm1 : ⟪u m₀, u m₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_schrodingerEigenfunction, one_pow]
      rw [hnorm1, mul_one]
    · intro j _ hjm
      have hne : (⟨j.1, by omega⟩ : Fin Ω.card) ≠ m₀ := by
        intro heq
        have hval : j.1 = m.1 := Fin.mk.inj heq
        exact hjm (Fin.ext hval)
      rw [horth.2 hne, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ m))
  rw [hsum_m, sub_self]

/-- Quadratic form identity for `trialFun`:
$\langle \phi_i, \widetilde{H} \phi_i \rangle =
  \lambda_i \|\phi_i\|^2 - 2 \sum_{x \in \Omega} \phi_i(x) \Gamma(g, u_i)(x) (2n)$. -/
theorem inner_trialFun_schrodinger_eq {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ)
    (hg : ∀ x : Fin n → ℤ, graphLaplacian (SimpleGraph.intLatticeGraph n) g x = 0)
    (k : ℕ) (hk : k ≤ Ω.card) (i : Fin k) :
    ⟪trialFun Ω V ρ hn hρ g k hk i,
      weightedSchrodingerLin Ω V ρ hn hρ (trialFun Ω V ρ hn hρ g k hk i)⟫_ℝ =
      schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩ *
          ‖trialFun Ω V ρ hn hρ g k hk i‖ ^ 2 -
        2 * ∑ x ∈ Ω,
          latticeZeroExt Ω (trialFun Ω V ρ hn hρ g k hk i) x *
            carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x *
            (2 * (n : ℝ)) := by
  set G := SimpleGraph.intLatticeGraph n
  set φ := trialFun Ω V ρ hn hρ g k hk i
  set u := schrodingerEigenfunction Ω V ρ hn hρ
  set lam := schrodingerEigenvalue Ω V ρ hn hρ
  set i₀ : Fin Ω.card := ⟨i.1, by omega⟩
  have hpoint : ∀ x ∈ Ω,
      (-graphLaplacian G (latticeZeroExt Ω φ) x + V x * latticeZeroExt Ω φ x) =
        lam i₀ * ρ x * latticeZeroExt Ω φ x -
          2 * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x +
          ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            ρ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x := by
    intro x hx
    have hext :
        (fun v ↦ latticeZeroExt Ω φ v) =
          fun v ↦ g v * latticeZeroExt Ω (u i₀) v -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              latticeZeroExt Ω (u ⟨j.1, by omega⟩) v :=
      funext (latticeZeroExt_trialFun Ω V ρ hn hρ g k hk i)
    have hlap :
        graphLaplacian G (latticeZeroExt Ω φ) x =
          (g x * graphLaplacian G (latticeZeroExt Ω (u i₀)) x +
            2 * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x) -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              graphLaplacian G (latticeZeroExt Ω (u ⟨j.1, by omega⟩)) x := by
      change graphLaplacian G (fun v ↦ latticeZeroExt Ω φ v) x = _
      rw [hext, graphLaplacian_sub, graphLaplacian_mul_eq G g (latticeZeroExt Ω (u i₀)) x,
        hg x, graphLaplacian_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [graphLaplacian_smul]
    have heig_i := schrodingerEigenfunction_eq Ω V ρ hn hρ i₀ hx
    have heig_j : ∀ j : Fin k,
        -graphLaplacian G (latticeZeroExt Ω (u ⟨j.1, by omega⟩)) x +
          V x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x =
          lam ⟨j.1, by omega⟩ * ρ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x :=
      fun j ↦ schrodingerEigenfunction_eq Ω V ρ hn hρ ⟨j.1, by omega⟩ hx
    rw [hlap, latticeZeroExt_trialFun]
    calc -(g x * graphLaplacian G (latticeZeroExt Ω (u i₀)) x +
            2 * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              graphLaplacian G (latticeZeroExt Ω (u ⟨j.1, by omega⟩)) x) +
          V x * (g x * latticeZeroExt Ω (u i₀) x -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              latticeZeroExt Ω (u ⟨j.1, by omega⟩) x)
        = g x * (-graphLaplacian G (latticeZeroExt Ω (u i₀)) x +
            V x * latticeZeroExt Ω (u i₀) x) -
            2 * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              (-graphLaplacian G (latticeZeroExt Ω (u ⟨j.1, by omega⟩)) x +
                V x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x) := by
          rw [mul_sub, Finset.mul_sum]
          have hsub_sum :
              (∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
                  (-graphLaplacian G (latticeZeroExt Ω (u ⟨j.1, by omega⟩)) x +
                    V x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x)) =
                -(∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
                    graphLaplacian G (latticeZeroExt Ω (u ⟨j.1, by omega⟩)) x) +
                  (∑ j : Fin k, V x * (fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
                    latticeZeroExt Ω (u ⟨j.1, by omega⟩) x)) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          linarith
      _ = g x * (lam i₀ * ρ x * latticeZeroExt Ω (u i₀) x) -
            2 * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              (lam ⟨j.1, by omega⟩ * ρ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x) := by
          rw [heig_i]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [heig_j j]
      _ = lam i₀ * ρ x * (g x * latticeZeroExt Ω (u i₀) x -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              latticeZeroExt Ω (u ⟨j.1, by omega⟩) x) -
            2 * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x +
            ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              ρ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x := by
          rw [mul_sub, Finset.mul_sum]
          have hsum_diff :
              (∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
                  fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
                  ρ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x) -
                (∑ j : Fin k, lam i₀ * ρ x *
                  (fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
                    latticeZeroExt Ω (u ⟨j.1, by omega⟩) x)) =
              -(∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
                  (lam ⟨j.1, by omega⟩ * ρ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          linarith
  rw [weightedLatticeL2_inner_eq_sum]
  have hsum_eq :
      (∑ x : Ω, φ x * weightedSchrodingerLin Ω V ρ hn hρ φ x * ρ x.1 * (2 * (n : ℝ))) =
        (lam i₀ * ‖φ‖ ^ 2 -
          2 * ∑ x ∈ Ω, latticeZeroExt Ω φ x *
            carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x * (2 * (n : ℝ))) +
          ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            ⟪φ, u ⟨j.1, by omega⟩⟫_ℝ := by
    have hterm1 :
        lam i₀ * ‖φ‖ ^ 2 = ∑ x : Ω, lam i₀ * (φ x ^ 2 * ρ x.1 * (2 * (n : ℝ))) := by
      rw [weightedLatticeL2_norm_sq_eq_sum_omega, Finset.mul_sum, ← Finset.sum_coe_sort Ω]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [latticeZeroExt_coe]
    have hterm2 :
        2 * (∑ x ∈ Ω, latticeZeroExt Ω φ x *
            carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x * (2 * (n : ℝ))) =
          ∑ x : Ω, 2 * (φ x * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x.1 *
            (2 * (n : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort Ω]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [latticeZeroExt_coe]
    have hterm3 :
        (∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            ⟪φ, u ⟨j.1, by omega⟩⟫_ℝ) =
          ∑ x : Ω, ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            (φ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x.1 * ρ x.1 * (2 * (n : ℝ))) := by
      simp_rw [weightedLatticeL2_inner_eq_sum_omega, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort Ω]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [latticeZeroExt_coe]
    rw [hterm1, hterm2, hterm3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [weightedSchrodingerLin_apply]
    have hne : ρ x.1 ≠ 0 := (hρ x.1 x.2).ne'
    have hp := hpoint x.1 x.2
    rw [latticeZeroExt_coe] at hp
    calc φ x * ((-graphLaplacian G (latticeZeroExt Ω φ) x.1 + V x.1 * φ x) / ρ x.1) *
            ρ x.1 * (2 * (n : ℝ))
        = φ x * (-graphLaplacian G (latticeZeroExt Ω φ) x.1 + V x.1 * φ x) *
            (2 * (n : ℝ)) := by
          field_simp [hne]
      _ = φ x * (lam i₀ * ρ x.1 * φ x -
            2 * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x.1 +
            ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              ρ x.1 * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x.1) *
            (2 * (n : ℝ)) := by
          rw [hp]
      _ = (lam i₀ * (φ x ^ 2 * ρ x.1 * (2 * (n : ℝ))) -
            2 * (φ x * carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x.1 *
              (2 * (n : ℝ)))) +
            ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              (φ x * latticeZeroExt Ω (u ⟨j.1, by omega⟩) x.1 * ρ x.1 * (2 * (n : ℝ))) := by
          rw [mul_add, Finset.mul_sum, add_mul, Finset.sum_mul]
          refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have horth0 :
      (∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
          ⟪φ, u ⟨j.1, by omega⟩⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_trialFun_eigenfunction_eq_zero, mul_zero]
  rw [hsum_eq, horth0, add_zero]

/-- Rayleigh quotient estimate for `trialFun`:
$0 \le (\lambda_k - \lambda_i)\|\phi_i\|^2
  \le -2 \sum_{x \in \Omega} \phi_i(x) \Gamma(g, u_i)(x) (2n)$. -/
theorem rayleigh_trialFun_ineq {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ)
    (hg : ∀ x : Fin n → ℤ, graphLaplacian (SimpleGraph.intLatticeGraph n) g x = 0)
    {k : ℕ} (hk : k < Ω.card) (i : Fin k) :
    0 ≤ (schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ -
        schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩) *
      ‖trialFun Ω V ρ hn hρ g k hk.le i‖ ^ 2 ∧
    (schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ -
        schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩) *
      ‖trialFun Ω V ρ hn hρ g k hk.le i‖ ^ 2 ≤
      -2 * ∑ x ∈ Ω,
        latticeZeroExt Ω (trialFun Ω V ρ hn hρ g k hk.le i) x *
          carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x *
          (2 * (n : ℝ)) := by
  set φ := trialFun Ω V ρ hn hρ g k hk.le i
  have hi : i.1 < k := i.isLt
  have hle_eig :
      schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩ ≤
        schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ :=
    monotone_schrodingerEigenvalue Ω V ρ hn hρ (Fin.le_def.mpr (Nat.le_of_lt hi))
  have hnonneg :
      0 ≤ (schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ -
        schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩) * ‖φ‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hle_eig) (sq_nonneg _)
  have hray := rayleigh_quotient_le Ω V ρ hn hρ hk φ
    (fun j ↦ inner_trialFun_eigenfunction_eq_zero Ω V ρ hn hρ g k hk.le i j)
  rw [inner_trialFun_schrodinger_eq Ω V ρ hn hρ g hg k hk.le i] at hray
  exact ⟨hnonneg, by linarith⟩

end TrialFunctions

/-! ### Numerator Identity and Cauchy–Schwarz / Bessel Estimate -/

section NumeratorAndBessel

/-- The edge-gradient correction term
$I_g(u) = \frac{1}{4} \sum_{x, y \in B} \mu_{xy} (g(y) - g(x))^2 (u(y) - u(x))^2$. -/
noncomputable def gradCorrection {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (g u : (Fin n → ℤ) → ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
      ∑ y ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
        (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
          (g y - g x) ^ 2 * (u y - u x) ^ 2

/-- Definitional unfolding of `gradCorrection`. -/
lemma gradCorrection_def {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (g u : (Fin n → ℤ) → ℝ) :
    gradCorrection Ω g u =
      (1 / 4 : ℝ) *
        ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
          ∑ y ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
            (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
              (g y - g x) ^ 2 * (u y - u x) ^ 2 := rfl

/-- Exact numerator identity for any $g$ satisfying $\Delta g = 0$ and $\Delta(g^2) = 1 / n$:
$-2 \sum_{x \in \Omega} \phi_i(x) \Gamma(g, u_i)(x) (2n)
  = \frac{1}{2n}\sum_{x \in \Omega} u_i(x)^2 (2n) - I_g(u_i)
    + \sum_{j=0}^{k-1} (\lambda_i - \lambda_j) a_{ij}(g)^2$. -/
theorem numerator_eq_of_harmonic_sq {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ)
    (hg : ∀ x : Fin n → ℤ, graphLaplacian (SimpleGraph.intLatticeGraph n) g x = 0)
    (hg2 : ∀ x : Fin n → ℤ,
      graphLaplacian (SimpleGraph.intLatticeGraph n) (fun y ↦ g y ^ 2) x = 1 / (n : ℝ))
    (k : ℕ) (hk : k ≤ Ω.card) (i : Fin k) :
    (-2 * ∑ x ∈ Ω,
        latticeZeroExt Ω (trialFun Ω V ρ hn hρ g k hk i) x *
          carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x *
          (2 * (n : ℝ))) =
      (1 / (2 * (n : ℝ))) *
          (∑ x ∈ Ω,
            latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
              (2 * (n : ℝ))) -
        gradCorrection Ω g
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) +
        ∑ j : Fin k,
          (schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩ -
            schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 := by
  set G := SimpleGraph.intLatticeGraph n
  set B := closedNeighborFinset G Ω
  set μ : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun x y ↦ if G.Adj x y then 1 else 0
  set i₀ : Fin Ω.card := ⟨i.1, by omega⟩
  set ui := latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i₀)
  set φ := trialFun Ω V ρ hn hρ g k hk i
  have hsplit :
      (-2 * ∑ x ∈ Ω, latticeZeroExt Ω φ x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) =
        -(2 * ∑ x ∈ Ω, g x * ui x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) +
          ∑ j : Fin k, (schrodingerEigenvalue Ω V ρ hn hρ i₀ -
            schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
    have hb :
        (∑ j : Fin k, (schrodingerEigenvalue Ω V ρ hn hρ i₀ -
            schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) =
          2 * ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomm := two_mul_gradCoeff_eq Ω V ρ hn hρ g hg i₀ ⟨j.1, by omega⟩
      calc (schrodingerEigenvalue Ω V ρ hn hρ i₀ -
              schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2
          = fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              ((schrodingerEigenvalue Ω V ρ hn hρ i₀ -
                schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
                fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩) := by ring
        _ = fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              (2 * gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩) := by rw [hcomm]
        _ = 2 * (fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩) := by ring
    have h1 :
        (-2 * ∑ x ∈ Ω, latticeZeroExt Ω φ x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) =
          ∑ x ∈ Ω, (-2) * (latticeZeroExt Ω φ x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) :=
      Finset.mul_sum Ω _ (-2)
    have h2 :
        (2 * ∑ x ∈ Ω, g x * ui x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) =
          ∑ x ∈ Ω, 2 * (g x * ui x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) :=
      Finset.mul_sum Ω _ 2
    have h3 :
        (2 * ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩) =
          ∑ x ∈ Ω, ∑ j : Fin k, 2 * (fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨j.1, by omega⟩) x *
              carreDuChampBilin G g ui x * (2 * (n : ℝ)))) := by
      simp_rw [gradCoeff_def, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hb, h1, h2, h3, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have htrial_eq :
        latticeZeroExt Ω φ x * carreDuChampBilin G g ui x * (2 * (n : ℝ)) =
          g x * ui x * carreDuChampBilin G g ui x * (2 * (n : ℝ)) -
            ∑ j : Fin k, fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ *
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨j.1, by omega⟩) x *
                carreDuChampBilin G g ui x * (2 * (n : ℝ))) := by
      rw [latticeZeroExt_trialFun, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [htrial_eq, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  have hI_edges :
      (2 * ∑ x ∈ Ω, g x * ui x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) =
        ∑ x ∈ B, ∑ y ∈ B, μ x y * (g x * ui x) * (g y - g x) * (ui y - ui x) := by
    have hsupp : ∀ x ∉ Ω, g x * ui x * carreDuChampBilin G g ui x * (2 * (n : ℝ)) = 0 := by
      intro x hx
      have hui0 : ui x = 0 := latticeZeroExt_notMem _ hx
      simp [hui0]
    rw [← sum_closedNeighborFinset_eq_sum_omega Ω hsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul :
        2 * (g x * ui x * carreDuChampBilin G g ui x * (2 * (n : ℝ))) =
          g x * ui x * (2 * (carreDuChampBilin G g ui x * (G.degree x : ℝ))) := by
      rw [SimpleGraph.intLatticeGraph_degree]
      push_cast
      ring
    rw [hmul, carreDuChampBilin_mul_degree]
    simp_rw [Finset.mul_sum]
    have hsub : B.filter (fun y ↦ G.Adj x y) ⊆ G.neighborFinset x := by
      intro y hy
      rw [G.mem_neighborFinset]
      exact (Finset.mem_filter.mp hy).2
    have h1 :
        ∑ y ∈ G.neighborFinset x, g x * ui x * (2 * ((1 / 2 : ℝ) * ((g y - g x) * (ui y - ui x)))) =
          ∑ y ∈ B.filter (fun y ↦ G.Adj x y),
            g x * ui x * (2 * ((1 / 2 : ℝ) * ((g y - g x) * (ui y - ui x)))) := by
      refine (Finset.sum_subset hsub fun y hy hyB ↦ ?_).symm
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hyNotB : y ∉ B := fun h ↦ hyB (Finset.mem_filter.mpr ⟨h, hxy⟩)
      have hdiff : ui y - ui x = 0 := adj_edge_vanishes_outside_closedNeighborFinset G
        (fun z hz ↦ latticeZeroExt_notMem _ hz) hxy (Or.inr hyNotB)
      rw [hdiff]
      ring
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [μ]
    split_ifs <;> ring
  have hI_symm :
      (∑ x ∈ B, ∑ y ∈ B, μ x y * (g x * ui x) * (g y - g x) * (ui y - ui x)) =
        (1 / 4 : ℝ) *
          (∑ x ∈ B, ∑ y ∈ B, μ x y * (g y ^ 2 - g x ^ 2) * (ui y ^ 2 - ui x ^ 2)) +
          gradCorrection Ω g ui := by
    have hswap :
        (∑ x ∈ B, ∑ y ∈ B, μ x y * (g x * ui x) * (g y - g x) * (ui y - ui x)) =
          ∑ x ∈ B, ∑ y ∈ B, μ x y * (g y * ui y) * (g y - g x) * (ui y - ui x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hμ : μ x y = μ y x := by simp only [μ, G.adj_comm]
      rw [hμ]
      ring
    rw [gradCorrection_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have havg :
        (∑ x ∈ B, ∑ y ∈ B, μ x y * (g x * ui x) * (g y - g x) * (ui y - ui x)) =
          ∑ x ∈ B, ∑ y ∈ B,
            ((1 / 4 : ℝ) * (μ x y * (g y ^ 2 - g x ^ 2) * (ui y ^ 2 - ui x ^ 2)) +
              (1 / 4 : ℝ) * (μ x y * (g y - g x) ^ 2 * (ui y - ui x) ^ 2)) := by
      have hdouble :
          2 * (∑ x ∈ B, ∑ y ∈ B, μ x y * (g x * ui x) * (g y - g x) * (ui y - ui x)) =
            2 * ∑ x ∈ B, ∑ y ∈ B,
              ((1 / 4 : ℝ) * (μ x y * (g y ^ 2 - g x ^ 2) * (ui y ^ 2 - ui x ^ 2)) +
                (1 / 4 : ℝ) * (μ x y * (g y - g x) ^ 2 * (ui y - ui x) ^ 2)) := by
        calc 2 * (∑ x ∈ B, ∑ y ∈ B, μ x y * (g x * ui x) * (g y - g x) * (ui y - ui x))
            = (∑ x ∈ B, ∑ y ∈ B, μ x y * (g x * ui x) * (g y - g x) * (ui y - ui x)) +
                (∑ x ∈ B, ∑ y ∈ B, μ x y * (g y * ui y) * (g y - g x) * (ui y - ui x)) := by
                rw [← hswap]
                ring
          _ = 2 * ∑ x ∈ B, ∑ y ∈ B,
                ((1 / 4 : ℝ) * (μ x y * (g y ^ 2 - g x ^ 2) * (ui y ^ 2 - ui x ^ 2)) +
                  (1 / 4 : ℝ) * (μ x y * (g y - g x) ^ 2 * (ui y - ui x) ^ 2)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                ring
      linarith
    rw [havg]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hI_green :
      (1 / 4 : ℝ) *
          (∑ x ∈ B, ∑ y ∈ B, μ x y * (g y ^ 2 - g x ^ 2) * (ui y ^ 2 - ui x ^ 2)) =
        -(1 / (2 * (n : ℝ))) * ∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ)) := by
    have hsupp_sq : ∀ x ∉ Ω, ui x ^ 2 = 0 := by
      intro x hx
      have hui0 : ui x = 0 := latticeZeroExt_notMem _ hx
      rw [hui0, zero_pow two_ne_zero]
    have hgf := (greens_formula_finset G hsupp_sq (g := fun y ↦ g y ^ 2)).2
    have hcomm_prod :
        (∑ x ∈ B, ∑ y ∈ B, μ x y * (g y ^ 2 - g x ^ 2) * (ui y ^ 2 - ui x ^ 2)) =
          ∑ x ∈ B, ∑ y ∈ B, μ x y * (ui y ^ 2 - ui x ^ 2) * (g y ^ 2 - g x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hsum_lap :
        (∑ x ∈ B, graphLaplacian G (fun y ↦ g y ^ 2) x * ui x ^ 2 * (G.degree x : ℝ)) =
          (1 / (n : ℝ)) * ∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ)) := by
      have hsupp_term : ∀ x ∉ Ω,
          graphLaplacian G (fun y ↦ g y ^ 2) x * ui x ^ 2 * (G.degree x : ℝ) = 0 := by
        intro x hx
        rw [hsupp_sq x hx, mul_zero, zero_mul]
      rw [sum_closedNeighborFinset_eq_sum_omega Ω hsupp_term, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hg2 x, SimpleGraph.intLatticeGraph_degree]
      push_cast
      ring
    rw [hcomm_prod]
    calc (1 / 4 : ℝ) *
            (∑ x ∈ B, ∑ y ∈ B, μ x y * (ui y ^ 2 - ui x ^ 2) * (g y ^ 2 - g x ^ 2))
        = -(1 / 2 : ℝ) * (-(1 / 2 : ℝ) *
            ∑ x ∈ B, ∑ y ∈ B, μ x y * (ui y ^ 2 - ui x ^ 2) * (g y ^ 2 - g x ^ 2)) := by ring
      _ = -(1 / 2 : ℝ) *
            ∑ x ∈ B, graphLaplacian G (fun y ↦ g y ^ 2) x * ui x ^ 2 * (G.degree x : ℝ) := by
          rw [hgf]
      _ = -(1 / 2 : ℝ) * ((1 / (n : ℝ)) * ∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ))) := by
          rw [hsum_lap]
      _ = -(1 / (2 * (n : ℝ))) * ∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ)) := by ring
  rw [hsplit, hI_edges, hI_symm, hI_green]
  ring

/-- Cauchy–Schwarz and Bessel inequality for the trial function numerator:
$(-2 \sum_{x \in \Omega} \phi_i(x) \Gamma(g, u_i)(x) (2n))^2
  \le 4 \|\phi_i\|^2 \left(\sum_{x \in \Omega} \rho(x)^{-1} \Gamma(g, u_i)(x)^2 (2n)
    - \sum_{j=0}^{k-1} b_{ij}(g)^2\right)$
and nonnegativity of the second factor. -/
theorem numerator_sq_le {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ) (k : ℕ) (hk : k ≤ Ω.card) (i : Fin k) :
    0 ≤ (∑ x ∈ Ω, (ρ x)⁻¹ *
        carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
        (2 * (n : ℝ))) -
      ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 ∧
    (-2 * ∑ x ∈ Ω,
        latticeZeroExt Ω (trialFun Ω V ρ hn hρ g k hk i) x *
          carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x *
          (2 * (n : ℝ))) ^ 2 ≤
      4 * ‖trialFun Ω V ρ hn hρ g k hk i‖ ^ 2 *
        ((∑ x ∈ Ω, (ρ x)⁻¹ *
            carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
            (2 * (n : ℝ))) -
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) := by
  set G := SimpleGraph.intLatticeGraph n
  set i₀ : Fin Ω.card := ⟨i.1, by omega⟩
  set u := schrodingerEigenfunction Ω V ρ hn hρ
  set φ := trialFun Ω V ρ hn hρ g k hk i
  set w : WeightedLatticeL2 Ω ρ hn hρ :=
    weightedLatticeL2OfFun Ω ρ hn hρ fun x : Ω ↦
      carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x.1 / ρ x.1
  set v : WeightedLatticeL2 Ω ρ hn hρ :=
    w - ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ • u ⟨j.1, by omega⟩
  have hinner_w_u : ∀ j : Fin k,
      ⟪w, u ⟨j.1, by omega⟩⟫_ℝ = gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ := by
    intro j
    rw [weightedLatticeL2_inner_eq_sum_omega, gradCoeff_def]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [latticeZeroExt_mem _ hx, weightedLatticeL2OfFun_apply]
    have hne : ρ x ≠ 0 := (hρ x hx).ne'
    field_simp [hne]
    dsimp only [G, u]
    ring
  have hv_norm :
      ‖v‖ ^ 2 =
        (∑ x ∈ Ω, (ρ x)⁻¹ *
            carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x ^ 2 * (2 * (n : ℝ))) -
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
    have horth := orthonormal_schrodingerEigenfunction Ω V ρ hn hρ
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    have hww :
        ⟪w, w⟫_ℝ = ∑ x ∈ Ω, (ρ x)⁻¹ *
          carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x ^ 2 * (2 * (n : ℝ)) := by
      rw [weightedLatticeL2_inner_eq_sum_omega]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [latticeZeroExt_mem _ hx, weightedLatticeL2OfFun_apply]
      have hne : ρ x ≠ 0 := (hρ x hx).ne'
      field_simp [hne]
    have hwu :
        ⟪w, ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ • u ⟨j.1, by omega⟩⟫_ℝ =
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, hinner_w_u j, sq]
    have huw :
        ⟪∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ • u ⟨j.1, by omega⟩, w⟫_ℝ =
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
      rw [real_inner_comm, hwu]
    have huu :
        ⟪∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ • u ⟨j.1, by omega⟩,
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ • u ⟨j.1, by omega⟩⟫_ℝ =
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · have hnorm1 : ⟪u ⟨j.1, by omega⟩, u ⟨j.1, by omega⟩⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_schrodingerEigenfunction, one_pow]
        rw [real_inner_smul_left, inner_smul_right, hnorm1, mul_one, sq]
      · intro m _ hmj
        have hne : (⟨j.1, by omega⟩ : Fin Ω.card) ≠ ⟨m.1, by omega⟩ := by
          intro heq
          apply hmj
          ext
          exact (congrArg Fin.val heq).symm
        rw [real_inner_smul_left, inner_smul_right, horth.2 hne, mul_zero, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j))
    rw [hww, hwu, huw, huu]
    ring
  have hinner_φ_v :
      ⟪φ, v⟫_ℝ = ∑ x ∈ Ω, latticeZeroExt Ω φ x *
        carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x * (2 * (n : ℝ)) := by
    rw [inner_sub_right, inner_sum]
    have horth0 :
        (∑ j : Fin k,
          ⟪φ, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ • u ⟨j.1, by omega⟩⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right, inner_trialFun_eigenfunction_eq_zero, mul_zero]
    rw [horth0, sub_zero, weightedLatticeL2_inner_eq_sum_omega]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [latticeZeroExt_mem w hx, weightedLatticeL2OfFun_apply]
    have hne : ρ x ≠ 0 := (hρ x hx).ne'
    field_simp [hne]
  refine ⟨hv_norm ▸ sq_nonneg ‖v‖, ?_⟩
  have hcs : ⟪φ, v⟫_ℝ ^ 2 ≤ ‖φ‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le φ v
    rw [← sq, real_inner_self_eq_norm_sq φ, real_inner_self_eq_norm_sq v] at h
    exact h
  rw [hinner_φ_v, hv_norm] at hcs
  calc (-2 * ∑ x ∈ Ω, latticeZeroExt Ω φ x *
          carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x * (2 * (n : ℝ))) ^ 2
      = 4 * (∑ x ∈ Ω, latticeZeroExt Ω φ x *
          carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x * (2 * (n : ℝ))) ^ 2 := by ring
    _ ≤ 4 * (‖φ‖ ^ 2 * ((∑ x ∈ Ω, (ρ x)⁻¹ *
          carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x ^ 2 * (2 * (n : ℝ))) -
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 4 * ‖φ‖ ^ 2 * ((∑ x ∈ Ω, (ρ x)⁻¹ *
          carreDuChampBilin G g (latticeZeroExt Ω (u i₀)) x ^ 2 * (2 * (n : ℝ))) -
          ∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) := by ring

end NumeratorAndBessel

/-! ### Fundamental Single-Mode Yang / Hile–Protter Estimates -/

section FundamentalEstimates

private lemma mul_le_four_mul_of_sq_le {gap d N r : ℝ} (hr : 0 ≤ r)
    (h1 : 0 ≤ gap * d) (h2 : gap * d ≤ N) (h3 : N ^ 2 ≤ 4 * d * r) :
    gap * N ≤ 4 * r := by
  by_cases hN : N ≤ 0
  · have hN0 : N = 0 := le_antisymm hN (h1.trans h2)
    rw [hN0, mul_zero]
    exact mul_nonneg (by norm_num) hr
  · push Not at hN
    have hd : 0 < d := by
      by_contra hd_le
      push Not at hd_le
      have h4dr : 4 * d * r ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hd_le) hr
      have hNsq : 0 < N ^ 2 := sq_pos_of_pos hN
      linarith
    have hgap : 0 ≤ gap := nonneg_of_mul_nonneg_left h1 hd
    have hmul : gap * N * N ≤ 4 * r * N := by
      calc gap * N * N = gap * N ^ 2 := by ring
        _ ≤ gap * (4 * d * r) := mul_le_mul_of_nonneg_left h3 hgap
        _ = 4 * (gap * d) * r := by ring
        _ ≤ 4 * N * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hr
        _ = 4 * r * N := by ring
    exact le_of_mul_le_mul_right hmul hN

/-- First single-mode Yang/Hile–Protter estimate:
$(\lambda_k - \lambda_i)\left(\frac{1}{2n}\sum_{x \in \Omega} u_i(x)^2 (2n) - I_g(u_i)\right)
  + \sum_{j=0}^{k-1} (\lambda_k - \lambda_j)(\lambda_i - \lambda_j) a_{ij}(g)^2
  \le 4 \sum_{x \in \Omega} \rho(x)^{-1} \Gamma(g, u_i)(x)^2 (2n)$. -/
theorem yang_key_estimate_one {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ)
    (hg : ∀ x : Fin n → ℤ, graphLaplacian (SimpleGraph.intLatticeGraph n) g x = 0)
    (hg2 : ∀ x : Fin n → ℤ,
      graphLaplacian (SimpleGraph.intLatticeGraph n) (fun y ↦ g y ^ 2) x = 1 / (n : ℝ))
    {k : ℕ} (hk : k < Ω.card) (i : Fin k) :
    (schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ -
        schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩) *
      ((1 / (2 * (n : ℝ))) *
          (∑ x ∈ Ω,
            latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
              (2 * (n : ℝ))) -
        gradCorrection Ω g
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩))) +
      ∑ j : Fin k,
        (schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ -
          schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
        (schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩ -
          schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
        fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2 ≤
      4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
        carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
        (2 * (n : ℝ)) := by
  set G := SimpleGraph.intLatticeGraph n
  set i₀ : Fin Ω.card := ⟨i.1, by omega⟩
  set k₀ : Fin Ω.card := ⟨k, hk⟩
  set lam := schrodingerEigenvalue Ω V ρ hn hρ
  set ui := latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i₀)
  set φ := trialFun Ω V ρ hn hρ g k hk.le i
  have hray := rayleigh_trialFun_ineq Ω V ρ hn hρ g hg hk i
  have hcs := numerator_sq_le Ω V ρ hn hρ g k hk.le i
  have hcore := mul_le_four_mul_of_sq_le hcs.1 hray.1 hray.2 hcs.2
  rw [numerator_eq_of_harmonic_sq Ω V ρ hn hρ g hg hg2 k hk.le i] at hcore
  have hb_eq :
      4 * (∑ j : Fin k, gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) =
        ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) ^ 2 *
          fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm := two_mul_gradCoeff_eq Ω V ρ hn hρ g hg i₀ ⟨j.1, by omega⟩
    calc 4 * gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2
        = (2 * gradCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩) ^ 2 := by ring
      _ = ((lam i₀ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩) ^ 2 := by rw [hcomm]
      _ = (lam i₀ - lam ⟨j.1, by omega⟩) ^ 2 *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by ring
  rw [mul_sub, hb_eq] at hcore
  have hrearrange :
      (lam k₀ - lam i₀) *
          ((1 / (2 * (n : ℝ))) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ))) -
            gradCorrection Ω g ui) +
        ∑ j : Fin k, (lam k₀ - lam ⟨j.1, by omega⟩) * (lam i₀ - lam ⟨j.1, by omega⟩) *
          fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 =
        (lam k₀ - lam i₀) *
          ((1 / (2 * (n : ℝ))) * (∑ x ∈ Ω, ui x ^ 2 * (2 * (n : ℝ))) -
            gradCorrection Ω g ui +
            ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) +
          ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) ^ 2 *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
    have hmul_j :
        (lam k₀ - lam i₀) *
            (∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) =
          ∑ j : Fin k, (lam k₀ - lam i₀) *
            ((lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) :=
      Finset.mul_sum _ _ _
    rw [mul_add, hmul_j, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrearrange]
  linarith

/-- Second single-mode Yang/Hile–Protter estimate:
$(\lambda_k - \lambda_i)\left(\frac{1}{2n}\sum_{x \in \Omega} u_i(x)^2 (2n) - I_g(u_i)
    + \sum_{j=0}^{k-1} (\lambda_i - \lambda_j) a_{ij}(g)^2\right)
  \le 4 \sum_{x \in \Omega} \rho(x)^{-1} \Gamma(g, u_i)(x)^2 (2n)$. -/
theorem yang_key_estimate_two {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    (g : (Fin n → ℤ) → ℝ)
    (hg : ∀ x : Fin n → ℤ, graphLaplacian (SimpleGraph.intLatticeGraph n) g x = 0)
    (hg2 : ∀ x : Fin n → ℤ,
      graphLaplacian (SimpleGraph.intLatticeGraph n) (fun y ↦ g y ^ 2) x = 1 / (n : ℝ))
    {k : ℕ} (hk : k < Ω.card) (i : Fin k) :
    (schrodingerEigenvalue Ω V ρ hn hρ ⟨k, hk⟩ -
        schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩) *
      ((1 / (2 * (n : ℝ))) *
          (∑ x ∈ Ω,
            latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩) x ^ 2 *
              (2 * (n : ℝ))) -
        gradCorrection Ω g
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) +
        ∑ j : Fin k,
          (schrodingerEigenvalue Ω V ρ hn hρ ⟨i.1, by omega⟩ -
            schrodingerEigenvalue Ω V ρ hn hρ ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ^ 2) ≤
      4 * ∑ x ∈ Ω, (ρ x)⁻¹ *
        carreDuChampBilin (SimpleGraph.intLatticeGraph n) g
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ ⟨i.1, by omega⟩)) x ^ 2 *
        (2 * (n : ℝ)) := by
  have hest1 := yang_key_estimate_one Ω V ρ hn hρ g hg hg2 hk i
  set lam := schrodingerEigenvalue Ω V ρ hn hρ
  set i₀ : Fin Ω.card := ⟨i.1, by omega⟩
  set k₀ : Fin Ω.card := ⟨k, hk⟩
  have hsq_nonneg :
      0 ≤ ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) ^ 2 *
        fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hid :
      (lam k₀ - lam i₀) *
          ((1 / (2 * (n : ℝ))) *
              (∑ x ∈ Ω,
                latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i₀) x ^ 2 *
                  (2 * (n : ℝ))) -
            gradCorrection Ω g
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i₀)) +
            ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) +
        ∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) ^ 2 *
          fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 =
        (lam k₀ - lam i₀) *
          ((1 / (2 * (n : ℝ))) *
              (∑ x ∈ Ω,
                latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i₀) x ^ 2 *
                  (2 * (n : ℝ))) -
            gradCorrection Ω g
              (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i₀))) +
          ∑ j : Fin k, (lam k₀ - lam ⟨j.1, by omega⟩) * (lam i₀ - lam ⟨j.1, by omega⟩) *
            fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2 := by
    have hmul_j :
        (lam k₀ - lam i₀) *
            (∑ j : Fin k, (lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) =
          ∑ j : Fin k, (lam k₀ - lam i₀) *
            ((lam i₀ - lam ⟨j.1, by omega⟩) *
              fourierCoeff Ω V ρ hn hρ g i₀ ⟨j.1, by omega⟩ ^ 2) :=
      Finset.mul_sum _ _ _
    rw [mul_add, hmul_j, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Lower bound $\frac{1}{\rho_{\max}} \le \sum_{x \in \Omega} u_i(x)^2 (2n)$ for normalized
eigenfunctions under an upper density bound $\rho \le \rho_{\max}$ on $\Omega$. -/
theorem sum_eigenfunction_sq_ge {n : ℕ} (Ω : Finset (Fin n → ℤ))
    (V ρ : (Fin n → ℤ) → ℝ) (hn : 0 < n) (hρ : ∀ x ∈ Ω, 0 < ρ x)
    {ρ_max : ℝ} (hρ_max_pos : 0 < ρ_max) (hρ_max : ∀ x ∈ Ω, ρ x ≤ ρ_max)
    (i : Fin Ω.card) :
    1 / ρ_max ≤
      ∑ x ∈ Ω,
        latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i) x ^ 2 * (2 * (n : ℝ)) := by
  set u := schrodingerEigenfunction Ω V ρ hn hρ i
  have hnorm1 : 1 = ∑ x ∈ Ω, latticeZeroExt Ω u x ^ 2 * ρ x * (2 * (n : ℝ)) := by
    have h := weightedLatticeL2_norm_sq_eq_sum_omega u
    rw [norm_schrodingerEigenfunction, one_pow] at h
    exact h
  have hle :
      (∑ x ∈ Ω, latticeZeroExt Ω u x ^ 2 * ρ x * (2 * (n : ℝ))) ≤
        ρ_max * ∑ x ∈ Ω, latticeZeroExt Ω u x ^ 2 * (2 * (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have h1 :
        latticeZeroExt Ω u x ^ 2 * ρ x * (2 * (n : ℝ)) =
          ρ x * (latticeZeroExt Ω u x ^ 2 * (2 * (n : ℝ))) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hρ_max x hx) (mul_nonneg (sq_nonneg _) (by positivity))
  rw [← hnorm1] at hle
  rw [div_le_iff₀' hρ_max_pos]
  exact hle

/-- Coordinate sum bound $\sum_{\alpha=0}^{n-1} I_{x_\alpha}(u_i) \le \frac{\lambda_i}{2}$ for
normalized eigenfunctions when $V \ge 0$ on $\Omega$. -/
theorem sum_gradCorrection_coordFun_le {n : ℕ} {Ω : Finset (Fin n → ℤ)}
    {V ρ : (Fin n → ℤ) → ℝ} (hn : 0 < n) (hV : ∀ x ∈ Ω, 0 ≤ V x)
    (hρ : ∀ x ∈ Ω, 0 < ρ x) (i : Fin Ω.card) :
    ∑ α : Fin n,
        gradCorrection Ω (coordFun α)
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) ≤
      schrodingerEigenvalue Ω V ρ hn hρ i / 2 := by
  set ui := latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)
  have hcoord :
      (∑ α : Fin n, gradCorrection Ω (coordFun α) ui) =
        (1 / 2 : ℝ) * ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
          carreDuChamp (SimpleGraph.intLatticeGraph n) ui x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) := by
    have hsum := latticeGradEnergy_coord_sum_finset Ω
      (fun x hx ↦ latticeZeroExt_notMem (schrodingerEigenfunction Ω V ρ hn hρ i) hx)
    change (∑ α : Fin n,
        gradCorrection Ω (coordFun α)
          (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i))) =
      (1 / 2 : ℝ) * ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) Ω,
        carreDuChamp (SimpleGraph.intLatticeGraph n)
            (latticeZeroExt Ω (schrodingerEigenfunction Ω V ρ hn hρ i)) x *
          ((SimpleGraph.intLatticeGraph n).degree x : ℝ)
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [gradCorrection_def]
    ring
  rw [hcoord]
  have hle := sum_carreDuChamp_eigenfunction_le hn hV hρ i
  linarith

end FundamentalEstimates

end Papers.arxiv_2601_10523
