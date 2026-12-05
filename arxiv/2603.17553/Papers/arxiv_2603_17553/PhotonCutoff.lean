module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On dynamical
   semigroup for damped driven Jaynes-Cummings equations", arXiv:2603.17553 (v1),
   https://arxiv.org/abs/2603.17553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17553.Semigroup
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Unconditional Adjoint Dissipativity via Photon-Number Tent Cutoff

This module resolves the full-domain adjoint dissipativity condition for the damped driven
Jaynes–Cummings generator $\mathbb{A} = K + \gamma D$ on $\mathrm{HS}$ by introducing the
piecewise-linear photon-number tent cutoff `tentCutoffCore`:
$$\rho_N = W_N \sigma W_N, \qquad
  w_N(n) = \begin{cases} 1 & n \le N, \\ (2N - n)/N & N < n < 2N, \\ 0 & n \ge 2N. \end{cases}$$

For any physical Jaynes–Cummings pumping operator `IsPhysicalJCPumping` (an arbitrary Hermitian
spin-matrix polynomial in $a^\dagger a$ plus a linear bosonic drive $a \otimes B + a^\dagger
\otimes B^\dagger$):
1. `tentCutoffCore ket (N + 1) σ → σ` in $\mathrm{HS}$ as $N \to \infty$;
2. The Liouvillian pairing $\langle \sigma, K \rho_{N+1} \rangle_{\mathrm{HS}}$ tends to $0$ as
   $N \to \infty$ (diagonal terms cancel identically, and linear-drive terms telescope to
   $O(N^{-1/2})$);
3. For the shifted basic dissipator $D_1 - c I$ ($c \ge 1/2$),
   $\langle \sigma, (D_1 - c I)\rho_N \rangle_{\mathrm{HS}} \le 0$ for every $N \ge 1$;
4. For the symmetric dissipator $D_{\mathrm{sym}} = D_1 + D_{a^\dagger}$,
   $\langle \sigma, D_{\mathrm{sym}}\rho_{N+1} \rangle_{\mathrm{HS}}$ is bounded above by an
   explicit high-mode tail tending to $0$;
5. Consequently, $\langle \sigma, \mathbb{A}^\dagger \sigma \rangle_{\mathrm{HS}} \le 0$ holds
   unconditionally on the entire Hilbert-space adjoint domain $\mathcal{D}(\mathbb{A}^\dagger)$
   for $D = 0$, $D = D_1 - c I$ ($c \ge 1/2$), and $D = D_{\mathrm{sym}}$.

## Source correspondence

Addresses the unverified full-domain adjoint hypothesis of `arXiv:2603.17553v1`
(Theorem 2.4 `\label{tm2}` / Lemma 4.1 `\label{lnp}`) on $\mathcal{D}(\mathbb{A}^\dagger)
\setminus \mathcal{D}$ for physical driven Jaynes–Cummings pumping operators and concrete
bosonic dissipators.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_17553

noncomputable section

open Filter Topology
open scoped InnerProductSpace

universe u

section PhysicalPumping

private def physicalJCPoly (diagTerms : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ))
    (B : Matrix (Fin 2) (Fin 2) ℂ) : BosonPoly :=
  (diagTerms.map fun km ↦ (bpNumber ^ km.1) * bpMat km.2).sum +
    (bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose)

private lemma bosonPolyStar_list_sum (L : List BosonPoly) :
    bosonPolyStar L.sum = (L.map bosonPolyStar).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma commute_bpMat_bpNumber_pow (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    Commute (bpMat M) (bpNumber ^ k) := by
  rw [bpNumber_def]
  exact ((commute_bpMat_bpCreate M).mul_right (commute_bpMat_bpAnnihil M)).pow_right k

private lemma bosonPolyStar_bpNumber_pow (k : ℕ) : bosonPolyStar (bpNumber ^ k) = bpNumber ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ, bosonPolyStar_mul, bosonPolyStar_bpNumber, ih]
    rw [← pow_succ']

private lemma bosonPolyStar_physicalJCPoly {diagTerms : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)}
    (hdiag : ∀ km ∈ diagTerms, km.2.IsHermitian) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    bosonPolyStar (physicalJCPoly diagTerms B) = physicalJCPoly diagTerms B := by
  rw [physicalJCPoly, bosonPolyStar_add, bosonPolyStar_list_sum, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun km hkm ↦ ?_
    simp only [Function.comp_apply, bosonPolyStar_mul, bosonPolyStar_bpMat, (hdiag km hkm).eq,
      bosonPolyStar_bpNumber_pow, (commute_bpMat_bpNumber_pow km.2 km.1).eq]
  · rw [bosonPolyStar_add, bosonPolyStar_mul, bosonPolyStar_mul, bosonPolyStar_bpMat,
      bosonPolyStar_bpMat, bosonPolyStar_bpAnnihil, bosonPolyStar_bpCreate,
      Matrix.conjTranspose_conjTranspose, (commute_bpMat_bpCreate B.conjTranspose).eq,
      (commute_bpMat_bpAnnihil B).eq, add_comm]

/-- Physical class of driven Jaynes–Cummings pumping operators on $X_\infty$: an arbitrary
Hermitian spin-matrix polynomial in $a^\dagger a$ plus a linear bosonic drive
$a \otimes B + a^\dagger \otimes B^\dagger$. -/
def IsPhysicalJCPumping {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) : Prop :=
  ∃ (diagTerms : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) (B : Matrix (Fin 2) (Fin 2) ℂ),
    (∀ km ∈ diagTerms, km.2.IsHermitian) ∧
      evalBosonPoly ket
        ((diagTerms.map fun km ↦ (bpNumber ^ km.1) * bpMat km.2).sum +
          (bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose)) = Ae

/-- Definitional unfolding of `IsPhysicalJCPumping`. -/
theorem isPhysicalJCPumping_def {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    IsPhysicalJCPumping ket Ae =
      (∃ (diagTerms : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) (B : Matrix (Fin 2) (Fin 2) ℂ),
        (∀ km ∈ diagTerms, km.2.IsHermitian) ∧ evalBosonPoly ket
          ((diagTerms.map fun km ↦ (bpNumber ^ km.1) * bpMat km.2).sum +
            (bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose)) = Ae) := by rfl

/-- Characterization equivalence for `IsPhysicalJCPumping`. -/
@[simp] theorem isPhysicalJCPumping_iff {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) :
    IsPhysicalJCPumping ket Ae ↔
      ∃ (diagTerms : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) (B : Matrix (Fin 2) (Fin 2) ℂ),
        (∀ km ∈ diagTerms, km.2.IsHermitian) ∧ evalBosonPoly ket
          ((diagTerms.map fun km ↦ (bpNumber ^ km.1) * bpMat km.2).sum +
            (bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose)) = Ae := by rfl

/-- Every physical Jaynes–Cummings pumping operator is a polynomial pumping operator. -/
theorem IsPhysicalJCPumping.isPolynomialPumping {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {ket : HilbertBasis ℕ ℂ F}
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)} (hAe : IsPhysicalJCPumping ket Ae) :
    IsPolynomialPumping ket Ae :=
  let ⟨_, _, _, hP⟩ := hAe; (isPolynomialPumping_iff ket Ae).mpr ⟨_, hP⟩

/-- Every physical Jaynes–Cummings pumping operator is symmetric on $X_\infty$. -/
theorem IsPhysicalJCPumping.isSymmetricPumping {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {ket : HilbertBasis ℕ ℂ F}
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)} (hAe : IsPhysicalJCPumping ket Ae) :
    IsSymmetricPumping ket Ae := by
  rcases hAe with ⟨d, B, hd, rfl⟩
  exact isSymmetricPumping_evalBosonPoly_of_star_eq ket (bosonPolyStar_physicalJCPoly hd B)

/-- The zero operator satisfies `IsPhysicalJCPumping`. -/
theorem isPhysicalJCPumping_zero {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) : IsPhysicalJCPumping ket 0 :=
  ⟨[], 0, fun _ h ↦ by simp at h, by simp⟩

/-- Sums of physical Jaynes–Cummings pumping operators remain physical. -/
theorem IsPhysicalJCPumping.add {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ket : HilbertBasis ℕ ℂ F} {Ae₁ Ae₂ : Module.End ℂ ↥(finiteKetSubmodule ket)}
    (h₁ : IsPhysicalJCPumping ket Ae₁) (h₂ : IsPhysicalJCPumping ket Ae₂) :
    IsPhysicalJCPumping ket (Ae₁ + Ae₂) := by
  rcases h₁ with ⟨d₁, B₁, hd₁, hP₁⟩; rcases h₂ with ⟨d₂, B₂, hd₂, hP₂⟩
  refine ⟨d₁ ++ d₂, B₁ + B₂, fun km hkm ↦ (List.mem_append.mp hkm).elim (hd₁ km) (hd₂ km), ?_⟩
  rw [← hP₁, ← hP₂, ← map_add]; congr 1
  simp only [List.map_append, List.sum_append, Matrix.conjTranspose_add, bpMat_add, mul_add]; abel

private lemma sum_map_smul_diagTerms (c : ℂ) (diagTerms : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) :
    ((diagTerms.map fun km ↦ (km.1, c • km.2)).map
        fun km ↦ (bpNumber ^ km.1) * bpMat km.2).sum =
      c • (diagTerms.map fun km ↦ (bpNumber ^ km.1) * bpMat km.2).sum := by
  induction diagTerms with
  | nil => simp
  | cons km ds ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, bpMat_smul, mul_smul_comm, ih,
      List.map_cons, List.sum_cons, smul_add]

/-- Real scalar multiples of physical Jaynes–Cummings pumping operators remain physical. -/
theorem IsPhysicalJCPumping.smul {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ket : HilbertBasis ℕ ℂ F} {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)}
    (hAe : IsPhysicalJCPumping ket Ae) (r : ℝ) : IsPhysicalJCPumping ket (r • Ae) := by
  rcases hAe with ⟨diagTerms, B, hdiag, hP⟩
  refine ⟨diagTerms.map fun km ↦ (km.1, (r : ℂ) • km.2), (r : ℂ) • B, fun km hkm ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hkm with ⟨km₀, hkm₀, rfl⟩
    exact (hdiag km₀ hkm₀).smul (Complex.conj_ofReal r)
  · have hrB : ((r : ℂ) • B).conjTranspose = (r : ℂ) • B.conjTranspose := by
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    rw [← hP, ← evalBosonPoly_real_smul]; congr 1
    rw [show ∀ x : BosonPoly, r • x = (r : ℂ) • x from fun _ ↦ rfl]
    simp only [smul_add, sum_map_smul_diagTerms, hrB, bpMat_smul, mul_smul_comm]

/-- Coherent linear bosonic drive $a \otimes B + a^\dagger \otimes B^\dagger$ satisfies
`IsPhysicalJCPumping`. -/
theorem isPhysicalJCPumping_coherentDrive {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    IsPhysicalJCPumping ket
      (evalBosonPoly ket (bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose)) :=
  ⟨[], B, fun _ h ↦ by simp at h, by simp⟩

/-- The linear quadrature pumping $a + a^\dagger$ satisfies `IsPhysicalJCPumping`. -/
theorem isPhysicalJCPumping_annihil_add_create {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) :
    IsPhysicalJCPumping ket (evalBosonPoly ket (bpAnnihil + bpCreate)) :=
  ⟨[], 1, fun _ h ↦ by simp at h, by simp⟩

/-- The photon number operator $a^\dagger a$ satisfies `IsPhysicalJCPumping`. -/
theorem isPhysicalJCPumping_numberOp {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) : IsPhysicalJCPumping ket (numberOp ket) :=
  ⟨[(1, 1)], 0, fun km hkm ↦ by
    simp only [List.mem_singleton] at hkm; subst hkm; exact Matrix.isHermitian_one,
    by simp [evalBosonPoly_bpNumber]⟩

/-- Any Hermitian spin-matrix polynomial term $(a^\dagger a)^k \otimes M$ satisfies
`IsPhysicalJCPumping`. -/
theorem isPhysicalJCPumping_numberPow_mat {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (k : ℕ)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    IsPhysicalJCPumping ket (evalBosonPoly ket (bpNumber ^ k * bpMat M)) :=
  ⟨[(k, M)], 0, fun km hkm ↦ by simp only [List.mem_singleton] at hkm; subst hkm; exact hM,
    by simp⟩

private lemma exists_physicalDecomp_jcHamiltonianPoly {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {ket : HilbertBasis ℕ ℂ F}
    {Ae : Module.End ℂ ↥(finiteKetSubmodule ket)} (hAe : IsPhysicalJCPumping ket Ae)
    (ωc ωa p : ℝ) :
    ∃ (Hdiag : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) (B' : Matrix (Fin 2) (Fin 2) ℂ)
      (P : BosonPoly), (∀ km ∈ Hdiag, km.2.IsHermitian) ∧ evalBosonPoly ket P = Ae ∧
      jcHamiltonianPoly ωc ωa p P = physicalJCPoly Hdiag B' := by
  rcases hAe with ⟨diagTerms, B, hdiag, hP⟩
  let P := physicalJCPoly diagTerms B
  let Hdiag : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ) :=
    [(1, (ωc : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)),
      (0, ((ωa / 2 : ℝ) : ℂ) • pauliSigma3Mat)] ++
      diagTerms.map fun km ↦ (km.1, (p : ℂ) • km.2)
  let B' : Matrix (Fin 2) (Fin 2) ℂ := (p : ℂ) • (pauliSigma1Mat + B)
  refine ⟨Hdiag, B', P, fun km hkm ↦ ?_, hP, ?_⟩
  · simp only [Hdiag, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hkm
    rcases hkm with (rfl | rfl) | ⟨km₀, hkm₀, rfl⟩
    · exact Matrix.isHermitian_one.smul (Complex.conj_ofReal ωc)
    · exact isHermitian_pauliSigma3Mat.smul (Complex.conj_ofReal _)
    · exact (hdiag km₀ hkm₀).smul (Complex.conj_ofReal p)
  · have hpB' : B'.conjTranspose = (p : ℂ) • (pauliSigma1Mat + B.conjTranspose) := by
      simp only [B', Matrix.conjTranspose_smul, Matrix.conjTranspose_add, RCLike.star_def,
        Complex.conj_ofReal, conjTranspose_pauliSigma1Mat]
    have hpDiag := sum_map_smul_diagTerms (p : ℂ) diagTerms
    rw [physicalJCPoly]
    simp only [Hdiag, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, pow_one, pow_zero, one_mul, hpDiag, hpB',
      bpMat_smul, bpMat_one, mul_smul_comm, mul_one, bpMat_add, mul_add]
    dsimp only [B', P, physicalJCPoly]
    rw [bpMat_smul, bpMat_add, mul_smul_comm, mul_add, jcHamiltonianPoly_def,
      freeHamiltonianPoly_def, add_mul]
    simp only [smul_add]; abel

end PhysicalPumping

section TentCutoff

/-- Piecewise-linear photon-number tent cutoff weight $w_N(n)$ supported on $[0, 2N)$. -/
def tentWeight (N n : ℕ) : ℝ :=
  if n ≤ N then 1 else if n < 2 * N then (2 * N - n : ℝ) / (N : ℝ) else 0

/-- Definitional unfolding of `tentWeight`. -/
theorem tentWeight_def (N n : ℕ) :
    tentWeight N n =
      if n ≤ N then 1 else if n < 2 * N then (2 * N - n : ℝ) / (N : ℝ) else 0 := by rfl

/-- `tentWeight N n` is nonnegative for all `N` and `n`. -/
theorem tentWeight_nonneg (N n : ℕ) : 0 ≤ tentWeight N n := by
  rw [tentWeight_def]; split_ifs with h1 h2
  · norm_num
  · have : (n : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2
    exact div_nonneg (by linarith) (Nat.cast_nonneg N)
  · rfl

/-- `tentWeight N n` is at most `1` for all `N` and `n`. -/
theorem tentWeight_le_one (N n : ℕ) : tentWeight N n ≤ 1 := by
  rw [tentWeight_def]; split_ifs with h1 h2
  · rfl
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have : (N : ℝ) < (n : ℝ) := by exact_mod_cast (not_le.mp h1)
    exact (div_le_one hNpos).mpr (by linarith)
  · norm_num

/-- `tentWeight N n = 1` on the plateau `n ≤ N`. -/
theorem tentWeight_eq_one_of_le {N n : ℕ} (hn : n ≤ N) : tentWeight N n = 1 := by
  simp [tentWeight_def, hn]

/-- `tentWeight N n = 0` outside the support `2 * N ≤ n` whenever `1 ≤ N`. -/
theorem tentWeight_eq_zero_of_ge {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 2 * N ≤ n) :
    tentWeight N n = 0 := by
  simp [tentWeight_def, show ¬ n ≤ N by omega, not_lt.mpr hn]

/-- Exact one-step decrement formula for `tentWeight` when `1 ≤ N`. -/
theorem tentWeight_sub_succ {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    tentWeight N n - tentWeight N (n + 1) =
      if N ≤ n ∧ n + 1 ≤ 2 * N then 1 / (N : ℝ) else 0 := by
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [tentWeight_def, tentWeight_def]
  rcases lt_trichotomy n N with hlt | rfl | hgt
  · simp [hlt.le, hlt, not_le.mpr hlt]
  · by_cases hn1 : n = 1
    · subst hn1; simp
    · have hlt : n + 1 < 2 * n := by omega
      simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega, hlt, hlt.le, and_self]
      push_cast; field_simp [hNpos]; ring
  · by_cases htop : n + 1 < 2 * N
    · have h : ¬ n ≤ N ∧ n < 2 * N ∧ ¬ n + 1 ≤ N ∧ N ≤ n ∧ n + 1 ≤ 2 * N := by omega
      simp only [h.1, ↓reduceIte, h.2.1, h.2.2.1, htop, h.2.2.2, and_self]
      push_cast; field_simp [hNpos]; ring
    · by_cases hedge : n + 1 = 2 * N
      · have h : ¬ n ≤ N ∧ n < 2 * N ∧ ¬ n + 1 ≤ N ∧ N ≤ n ∧ n + 1 ≤ 2 * N := by omega
        simp only [h.1, ↓reduceIte, h.2.1, h.2.2.1, htop, h.2.2.2, and_self, sub_zero]
        have : (n : ℝ) + 1 = 2 * (N : ℝ) := by exact_mod_cast hedge
        rw [show (2 : ℝ) * (N : ℝ) - (n : ℝ) = 1 by linarith, one_div]
      · have h : ¬ n ≤ N ∧ ¬ n < 2 * N ∧ ¬ n + 1 ≤ N ∧ ¬ n + 1 < 2 * N ∧ ¬ n + 1 ≤ 2 * N := by
          omega
        simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- `tentWeight` is monotone decreasing in `n` whenever `1 ≤ N`. -/
theorem tentWeight_antitone {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    tentWeight N (n + 1) ≤ tentWeight N n := by
  rw [← sub_nonneg, tentWeight_sub_succ hN n]; split_ifs <;> positivity

/-- Adjacent `tentWeight` increments are bounded by `1 / N` whenever `1 ≤ N`. -/
theorem abs_tentWeight_succ_sub_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    |tentWeight N (n + 1) - tentWeight N n| ≤ 1 / (N : ℝ) := by
  rw [abs_sub_comm, tentWeight_sub_succ hN n]; split_ifs <;> simp [abs_of_nonneg]

/-- Key photon-gradient estimate $\sqrt{n+1}\,|w_N(n+1) - w_N(n)| \le \sqrt{2/N}$ for
`1 ≤ N`. -/
theorem sqrt_mul_abs_tentWeight_diff_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    Real.sqrt (n + 1 : ℝ) * |tentWeight N (n + 1) - tentWeight N n| ≤
      Real.sqrt (2 / (N : ℝ)) := by
  rw [abs_sub_comm, tentWeight_sub_succ hN n]
  split_ifs with hcond
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hle : (n + 1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hcond.2
    rw [abs_of_nonneg (by positivity), mul_one_div]
    calc Real.sqrt (n + 1 : ℝ) / (N : ℝ)
        ≤ Real.sqrt (2 * (N : ℝ)) / (N : ℝ) := by gcongr
      _ = Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((N : ℝ) ^ 2) := by rw [Real.sqrt_sq hNpos.le]
      _ = Real.sqrt (2 * (N : ℝ) / (N : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (2 / (N : ℝ)) := by congr 1; field_simp [hNpos.ne']
  · simp only [abs_zero, mul_zero]; positivity

private def tentCutoffComplex {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (σ : HermitianHS F) : finiteRankComplexCore ket :=
  ∑ n ∈ Finset.range (2 * N), ∑ n' ∈ Finset.range (2 * N),
    ∑ s : SpinSign, ∑ s' : SpinSign,
      (((tentWeight N n * tentWeight N n' : ℝ) : ℂ) * matrixEntry ket σ n s n' s') •
        ketBraOpMem ket n s n' s'

private lemma complexCoreStar_tentCutoffComplex {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (σ : HermitianHS F) :
    complexCoreStar ket (tentCutoffComplex ket N σ) = tentCutoffComplex ket N σ := by
  rw [tentCutoffComplex]
  simp only [map_sum, map_smulₛₗ, map_mul, Complex.conj_ofReal, star_matrixEntry,
    complexCoreStar_ketBraOpMem]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
    rw [mul_comm (tentWeight N n') (tentWeight N n)]

/-- Photon-number tent cutoff `tentCutoffCore ket N σ = W_N σ W_N` inside `finiteRankCore ket`. -/
def tentCutoffCore {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (σ : HermitianHS F) : finiteRankCore ket :=
  ⟨ofComplexCoreHermitian ket (tentCutoffComplex ket N σ)
      ((complexCoreStar_eq_self_iff ket _).mp (complexCoreStar_tentCutoffComplex ket N σ)),
    ofComplexCoreHermitian_mem_finiteRankCore ket _ _⟩

private lemma toComplexCore_tentCutoffCore {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (σ : HermitianHS F) :
    toComplexCore ket (tentCutoffCore ket N σ) = tentCutoffComplex ket N σ :=
  Subtype.ext <| by rw [coe_toComplexCore]; exact toHilbertSchmidtOp_ofComplexCoreHermitian ket _ _

/-- Matrix entry formula for `tentCutoffCore ket N σ` whenever `1 ≤ N`. -/
@[simp, grind =] theorem matrixEntry_tentCutoffCore {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) {N : ℕ} (hN : 1 ≤ N)
    (σ : HermitianHS F) (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    matrixEntry ket (tentCutoffCore ket N σ : HermitianHS F) n s n' s' =
      ((tentWeight N n * tentWeight N n' : ℝ) : ℂ) * matrixEntry ket σ n s n' s' := by
  rw [matrixEntry_eq_inner, HermitianHS.toCLM_def, ← inner_ketBraOp_left,
    ← coe_toComplexCore ket (tentCutoffCore ket N σ), toComplexCore_tentCutoffCore,
    tentCutoffComplex]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_ketBraOpMem, inner_sum,
    inner_smul_right, inner_ketBraOp]
  by_cases hn : n < 2 * N
  · by_cases hn' : n' < 2 * N
    · rw [Finset.sum_eq_single n (fun _ _ hm ↦ by simp [hm.symm])
          (fun h ↦ absurd (Finset.mem_range.mpr hn) h),
        Finset.sum_eq_single n' (fun _ _ hm' ↦ by simp [hm'.symm])
          (fun h ↦ absurd (Finset.mem_range.mpr hn') h),
        Finset.sum_eq_single s (fun _ _ hb ↦ by simp [hb.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single s' (fun _ _ hb' ↦ by simp [hb'.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · rw [tentWeight_eq_zero_of_ge hN (not_lt.mp hn'), mul_zero, Complex.ofReal_zero, zero_mul]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun m' hm' ↦ by
        simp [ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hm') (not_lt.mp hn'))]
  · rw [tentWeight_eq_zero_of_ge hN (not_lt.mp hn), zero_mul, Complex.ofReal_zero, zero_mul]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hm) (not_lt.mp hn))]

private lemma norm_sq_eq_tsum_matrixEntry_prod {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ρ : HermitianHS F) :
    ‖ρ‖ ^ 2 = ∑' q : (ℕ × SpinSign) × (ℕ × SpinSign),
      ‖matrixEntry ket ρ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 := by
  rw [HermitianHS.norm_def, ← (ketBraHilbertBasis ket).tsum_norm_sq_inner ρ.toHilbertSchmidtOp]
  exact tsum_congr fun q ↦ by
    rw [ketBraHilbertBasis_apply, inner_ketBraOp_left, ← HermitianHS.toCLM_def,
      ← matrixEntry_eq_inner]

/-- Strong convergence `tentCutoffCore ket (N + 1) σ → σ` in `HermitianHS F` as `N → ∞`. -/
theorem tendsto_tentCutoffCore {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (σ : HermitianHS F) :
    Filter.Tendsto (fun N : ℕ ↦ (tentCutoffCore ket (N + 1) σ : HermitianHS F))
      Filter.atTop (nhds σ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f : ℕ → (ℕ × SpinSign) × (ℕ × SpinSign) → ℝ := fun N q ↦
    (1 - tentWeight (N + 1) q.1.1 * tentWeight (N + 1) q.2.1) ^ 2 *
      ‖matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2
  have hsq : Filter.Tendsto
      (fun N : ℕ ↦ ‖(tentCutoffCore ket (N + 1) σ : HermitianHS F) - σ‖ ^ 2)
      Filter.atTop (nhds 0) := by
    rw [show (fun N : ℕ ↦ ‖(tentCutoffCore ket (N + 1) σ : HermitianHS F) - σ‖ ^ 2) =
        fun N : ℕ ↦ ∑' q : (ℕ × SpinSign) × (ℕ × SpinSign), f N q by
      ext N; rw [norm_sub_rev, norm_sq_eq_tsum_matrixEntry_prod ket]
      refine tsum_congr fun q ↦ ?_
      rw [matrixEntry_sub, matrixEntry_tentCutoffCore ket (Nat.succ_pos N),
        show matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2 -
            ((tentWeight (N + 1) q.1.1 * tentWeight (N + 1) q.2.1 : ℝ) : ℂ) *
              matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2 =
            ((1 - tentWeight (N + 1) q.1.1 * tentWeight (N + 1) q.2.1 : ℝ) : ℂ) *
              matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2 by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]]
    simpa using tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
      (summable_matrixEntry_norm_sq ket σ) (f := f) (g := fun _ ↦ (0 : ℝ))
      (fun q ↦ tendsto_atTop_of_eventually_const (i₀ := max q.1.1 q.2.1) fun N hN ↦ by
        simp [f, tentWeight_eq_one_of_le (le_trans (le_max_left _ _) (le_trans hN (Nat.le_succ N))),
          tentWeight_eq_one_of_le (le_trans (le_max_right _ _) (le_trans hN (Nat.le_succ N)))])
      (Eventually.of_forall fun N q ↦ by
        have hw0 : 0 ≤ tentWeight (N + 1) q.1.1 * tentWeight (N + 1) q.2.1 :=
          mul_nonneg (tentWeight_nonneg _ _) (tentWeight_nonneg _ _)
        have hw1 : tentWeight (N + 1) q.1.1 * tentWeight (N + 1) q.2.1 ≤ 1 :=
          (mul_le_mul (tentWeight_le_one _ _) (tentWeight_le_one _ _)
            (tentWeight_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq

end TentCutoff

section LiouvillianLimit

private lemma inner_toHS_rankOneCore {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (σ : HermitianHS F) (h w : finiteKetSubmodule ket) :
    ⟪σ.toHilbertSchmidtOp, (rankOneCore ket h w : ComplexHSOp F)⟫_ℂ =
      ⟪(h : JCStateSpace F), σ.toCLM (w : JCStateSpace F)⟫_ℂ := by
  rw [coe_rankOneCore]; rcases h with ⟨h, hh⟩; rcases w with ⟨w, hw⟩
  rw [finiteKetSubmodule_def] at hh hw
  change ⟪σ.toHilbertSchmidtOp, TauCeti.HilbertSchmidtOp.rankOne h w⟫_ℂ = ⟪h, σ.toCLM w⟫_ℂ
  refine Submodule.span_induction (fun _ ⟨⟨n, s⟩, hns⟩ ↦ hns ▸ ?_)
    (by simp [TauCeti.HilbertSchmidtOp.rankOne_zero_right])
    (fun _ _ _ _ hx hy ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_add_right, inner_add_right, map_add, inner_add_right,
        hx, hy])
    (fun c _ _ hx ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_smul_right, inner_smul_right, map_smul,
        inner_smul_right, hx]) hw
  refine Submodule.span_induction (fun _ ⟨⟨n', s'⟩, hn's'⟩ ↦ hn's' ▸ ?_)
    (by simp [TauCeti.HilbertSchmidtOp.rankOne_zero_left])
    (fun _ _ _ _ hx hy ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_add_left, inner_add_right, inner_add_left, hx, hy])
    (fun c _ _ hx ↦ by
      rw [TauCeti.HilbertSchmidtOp.rankOne_smul_left, inner_smul_right, inner_smul_left, hx]) hh
  dsimp only
  rw [← ketBraOp_def, ← inner_conj_symm, inner_ketBraOp_left, ← HermitianHS.toCLM_def,
    ← matrixEntry_eq_inner, star_matrixEntry, matrixEntry_eq_inner]

private lemma inner_sandwichBosonPoly_tentCutoffCore {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (Q R : BosonPoly) (N : ℕ)
    (σ : HermitianHS F) :
    ⟪σ.toHilbertSchmidtOp,
        (sandwichBosonPoly ket Q R (toComplexCore ket (tentCutoffCore ket N σ)) :
          ComplexHSOp F)⟫_ℂ =
      ∑ n ∈ Finset.range (2 * N), ∑ n' ∈ Finset.range (2 * N),
        ∑ s : SpinSign, ∑ s' : SpinSign,
          ((tentWeight N n * tentWeight N n' : ℝ) : ℂ) * matrixEntry ket σ n s n' s' *
            ⟪(evalBosonPoly ket (bosonPolyStar R) (basisKetMem ket n' s') : JCStateSpace F),
              σ.toCLM (evalBosonPoly ket Q (basisKetMem ket n s) : JCStateSpace F)⟫_ℂ := by
  rw [toComplexCore_tentCutoffCore, tentCutoffComplex]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum,
    inner_smul_right, sandwichBosonPoly_ketBraOpMem, inner_toHS_rankOneCore, mul_assoc]

private lemma inner_tentCutoffCore_self_complex {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (σ : HermitianHS F) :
    ⟪σ.toHilbertSchmidtOp, (toComplexCore ket (tentCutoffCore ket N σ) : ComplexHSOp F)⟫_ℂ =
      ∑ n ∈ Finset.range (2 * N), ∑ n' ∈ Finset.range (2 * N),
        ∑ s : SpinSign, ∑ s' : SpinSign,
          ((tentWeight N n * tentWeight N n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := inner_sandwichBosonPoly_tentCutoffCore ket 1 1 N σ
  rw [sandwichBosonPoly_one_one, LinearMap.id_apply, bosonPolyStar_one, map_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  simp only [one_apply_eq_self, coe_basisKetMem]
  rw [← matrixEntry_eq_inner, matrixEntry_symm ket σ n s n' s', mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast; ring

private lemma toHilbertSchmidtOp_liouvillianOnCore_eq {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) (hAe1 : IsPolynomialPumping ket Ae)
    (hAe2 : IsSymmetricPumping ket Ae) {P : BosonPoly} (hP : evalBosonPoly ket P = Ae)
    (ρ : finiteRankCore ket) :
    (liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ).toHilbertSchmidtOp =
      (((-Complex.I) •
          (sandwichBosonPoly ket (jcHamiltonianPoly ωc ωa p P) 1 (toComplexCore ket ρ) -
            sandwichBosonPoly ket 1 (jcHamiltonianPoly ωc ωa p P) (toComplexCore ket ρ)) :
          finiteRankComplexCore ket) : ComplexHSOp F) := by
  let HP := jcHamiltonianPoly ωc ωa p P
  have hHP := evalBosonPoly_jcHamiltonianPoly ket ωc ωa p hP
  have hsym := (isSymmetricPumping_iff ket _).mp (isSymmetric_jcHamiltonianOp ket ωc ωa p hAe2)
  let Lc : finiteRankComplexCore ket :=
    toComplexCore ket ⟨liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ,
      liouvillianOnCore_mem_finiteRankCore ket ωc ωa p Ae hAe1 hAe2 ρ⟩
  suffices hsub : Lc = (-Complex.I) •
      (sandwichBosonPoly ket HP 1 (toComplexCore ket ρ) -
        sandwichBosonPoly ket 1 HP (toComplexCore ket ρ)) by
    simpa [Lc, coe_toComplexCore] using congrArg Subtype.val hsub
  refine ext_finiteRankComplexCore_of_inner ket fun u v ↦ ?_
  rw [show (Lc : ComplexHSOp F).toContinuousLinearMap =
      (liouvillianOnCore ket ωc ωa p Ae hAe1 hAe2 ρ).toCLM by
    rw [coe_toComplexCore, HermitianHS.toCLM_def]]
  rw [inner_liouvillianOnCore_apply, Submodule.coe_smul_of_tower, Submodule.coe_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, smul_apply, sub_apply,
    inner_smul_right, inner_sub_right]
  have h1 : ⟪(u : JCStateSpace F),
      (sandwichBosonPoly ket HP 1 (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap
        (v : JCStateSpace F)⟫_ℂ =
      ⟪(jcHamiltonianOp ket ωc ωa p Ae u : JCStateSpace F),
        (ρ : HermitianHS F).toCLM (v : JCStateSpace F)⟫_ℂ := by
    rw [inner_sandwichBosonPoly_apply, map_one]; simp only [one_apply_eq_self]
    rw [← coe_applyComplexCore ket (toComplexCore ket ρ) v, inner_evalBosonPoly_eq_star,
      bosonPolyStar_bosonPolyStar, hHP, ← hsym u (applyComplexCore ket (toComplexCore ket ρ) v),
      coe_applyComplexCore, coe_toComplexCore, ← HermitianHS.toCLM_def]
  have h2 : ⟪(u : JCStateSpace F),
      (sandwichBosonPoly ket 1 HP (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap
        (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F),
        (ρ : HermitianHS F).toCLM (jcHamiltonianOp ket ωc ωa p Ae v : JCStateSpace F)⟫_ℂ := by
    rw [inner_sandwichBosonPoly_apply, bosonPolyStar_one, map_one]; simp only [one_apply_eq_self]
    rw [hHP, coe_toComplexCore, ← HermitianHS.toCLM_def]
  rw [h1, h2]

private lemma sandwichBosonPoly_list_sum_left {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (L : List BosonPoly) (R : BosonPoly)
    (T : finiteRankComplexCore ket) :
    sandwichBosonPoly ket L.sum R T = (L.map fun Q ↦ sandwichBosonPoly ket Q R T).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [List.sum_cons, sandwichBosonPoly_add_left, ih]

private lemma sandwichBosonPoly_list_sum_right {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (Q : BosonPoly) (L : List BosonPoly)
    (T : finiteRankComplexCore ket) :
    sandwichBosonPoly ket Q L.sum T = (L.map fun R ↦ sandwichBosonPoly ket Q R T).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [List.sum_cons, sandwichBosonPoly_add_right, ih]

private lemma evalBosonPoly_numberPow_bpMat {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℕ) (s : SpinSign) :
    evalBosonPoly ket (bpNumber ^ k * bpMat M) (basisKetMem ket n s) =
      ∑ r : SpinSign, ((n : ℂ) ^ k * M r.toFin s.toFin) • basisKetMem ket n r := by
  have hpow : ∀ (m : ℕ) (r : SpinSign),
      (numberOp ket ^ m) (basisKetMem ket n r) = ((n : ℂ) ^ m) • basisKetMem ket n r := by
    intro m r; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, numberOp_basisKetMem, map_smul, ih, smul_smul, pow_succ']
  rw [map_mul, map_pow, evalBosonPoly_bpNumber, evalBosonPoly_bpMat, mul_apply_eq_comp,
    spinMatOp_basisKetMem, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_smul, hpow, smul_smul, mul_comm ((n : ℂ) ^ k) (M r.toFin s.toFin)]

private lemma inner_liouvillian_diag_tentCutoffCore_eq_zero {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (σ : HermitianHS F)
    (k : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    ⟪σ.toHilbertSchmidtOp,
        (sandwichBosonPoly ket (bpNumber ^ k * bpMat M) 1
          (toComplexCore ket (tentCutoffCore ket N σ)) : ComplexHSOp F)⟫_ℂ =
      ⟪σ.toHilbertSchmidtOp,
        (sandwichBosonPoly ket 1 (bpNumber ^ k * bpMat M)
          (toComplexCore ket (tentCutoffCore ket N σ)) : ComplexHSOp F)⟫_ℂ := by
  have hstar : bosonPolyStar (bpNumber ^ k * bpMat M) = bpNumber ^ k * bpMat M := by
    rw [bosonPolyStar_mul, bosonPolyStar_bpMat, hM.eq, bosonPolyStar_bpNumber_pow,
      (commute_bpMat_bpNumber_pow M k).eq]
  rw [inner_sandwichBosonPoly_tentCutoffCore, inner_sandwichBosonPoly_tentCutoffCore,
    bosonPolyStar_one, hstar, map_one]
  simp only [one_apply_eq_self]
  simp_rw [evalBosonPoly_numberPow_bpMat, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    coe_basisKetMem, map_sum, map_smul, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    Finset.mul_sum, ← matrixEntry_eq_inner]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  have hMentry : starRingEnd ℂ (M s'.toFin r.toFin) = M r.toFin s'.toFin := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A r.toFin s'.toFin) hM.eq
  have hnstar : starRingEnd ℂ ((n' : ℂ) ^ k) = (n' : ℂ) ^ k := by simp only [map_pow, map_natCast]
  rw [map_mul, hnstar, hMentry, mul_comm (tentWeight N n) (tentWeight N n')]; ring

private lemma sum_normSq_range_shift_le {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (σ : HermitianHS F) (N d : ℕ) :
    (∑ m ∈ Finset.range N, ∑ n' ∈ Finset.range N,
        ∑ s : SpinSign, ∑ s' : SpinSign, ‖matrixEntry ket σ (m + d) s n' s'‖ ^ 2) ≤ ‖σ‖ ^ 2 := by
  classical
  let S := (Finset.range N ×ˢ Finset.range N) ×ˢ
    ((Finset.univ : Finset SpinSign) ×ˢ (Finset.univ : Finset SpinSign))
  let φ : (ℕ × ℕ) × (SpinSign × SpinSign) → (ℕ × SpinSign) × (ℕ × SpinSign) :=
    fun x ↦ ((x.1.1 + d, x.2.1), (x.1.2, x.2.2))
  have hinj : Function.Injective φ := fun a b h ↦ Prod.ext
    (Prod.ext (Nat.add_right_cancel (congrArg (fun z ↦ z.1.1) h)) (congrArg (fun z ↦ z.2.1) h))
    (Prod.ext (congrArg (fun z ↦ z.1.2) h) (congrArg (fun z ↦ z.2.2) h))
  rw [show (∑ m ∈ Finset.range N, ∑ n' ∈ Finset.range N, ∑ s : SpinSign, ∑ s' : SpinSign,
      ‖matrixEntry ket σ (m + d) s n' s'‖ ^ 2) =
      ∑ q ∈ S.image φ, ‖matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 by
    rw [Finset.sum_image fun x _ y _ h ↦ hinj h]; simp only [S, φ, Finset.sum_product],
    norm_sq_eq_tsum_matrixEntry_prod ket σ]
  exact (summable_matrixEntry_norm_sq ket σ).sum_le_tsum (S.image φ) fun _ _ ↦ sq_nonneg _

private lemma re_mul_conj_le (z₁ z₂ : ℂ) :
    (z₁ * starRingEnd ℂ z₂).re ≤ (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2 := by
  have h1 := (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj] :
    ‖z₁ * starRingEnd ℂ z₂‖ = ‖z₁‖ * ‖z₂‖)
  linarith [two_mul_le_add_sq ‖z₁‖ ‖z₂‖]

private lemma sqrt_succ_mul_sqrt_succ_le (n n' : ℕ) :
    Real.sqrt (n + 1 : ℝ) * Real.sqrt (n' + 1 : ℝ) ≤ (n + n' + 2 : ℝ) / 2 := by
  have hsq := two_mul_le_add_sq (Real.sqrt (n + 1 : ℝ)) (Real.sqrt (n' + 1 : ℝ))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; linarith

private lemma abs_re_liouvillian_linear_tentCutoffCore_le {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) {M : ℕ} (hM : 1 ≤ M)
    (σ : HermitianHS F) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    |(⟪σ.toHilbertSchmidtOp,
        (((-Complex.I) •
            (sandwichBosonPoly ket (bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose) 1
              (toComplexCore ket (tentCutoffCore ket M σ)) -
            sandwichBosonPoly ket 1 (bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose)
              (toComplexCore ket (tentCutoffCore ket M σ))) :
            finiteRankComplexCore ket) : ComplexHSOp F)⟫_ℂ).re| ≤
      4 * (∑ r : SpinSign, ∑ s : SpinSign, ‖B r.toFin s.toFin‖) * ‖σ‖ ^ 2 *
        Real.sqrt (2 / (M : ℝ)) := by
  let Llin := bpAnnihil * bpMat B + bpCreate * bpMat B.conjTranspose
  let T := toComplexCore ket (tentCutoffCore ket M σ)
  have hLlin_star : bosonPolyStar Llin = Llin := by
    simp only [Llin, bosonPolyStar_add, bosonPolyStar_mul, bosonPolyStar_bpMat,
      bosonPolyStar_bpAnnihil, bosonPolyStar_bpCreate, Matrix.conjTranspose_conjTranspose,
      (commute_bpMat_bpCreate B.conjTranspose).eq, (commute_bpMat_bpAnnihil B).eq, add_comm]
  have hconj : ⟪σ.toHilbertSchmidtOp, (sandwichBosonPoly ket 1 Llin T : ComplexHSOp F)⟫_ℂ =
      starRingEnd ℂ ⟪σ.toHilbertSchmidtOp, (sandwichBosonPoly ket Llin 1 T : ComplexHSOp F)⟫_ℂ := by
    have hσhs : hsAdjoint σ.toHilbertSchmidtOp = σ.toHilbertSchmidtOp :=
      TauCeti.OperatorGauge.Carrier.ext <| by
        rw [toContinuousLinearMap_hsAdjoint, ← HermitianHS.toCLM_def, σ.adjoint_toCLM]
    calc ⟪σ.toHilbertSchmidtOp, (sandwichBosonPoly ket 1 Llin T : ComplexHSOp F)⟫_ℂ
        = ⟪hsAdjoint (hsAdjoint σ.toHilbertSchmidtOp),
            (sandwichBosonPoly ket 1 Llin T : ComplexHSOp F)⟫_ℂ := by rw [hsAdjoint_hsAdjoint]
      _ = ⟪hsAdjoint (sandwichBosonPoly ket 1 Llin T : ComplexHSOp F),
            hsAdjoint σ.toHilbertSchmidtOp⟫_ℂ := inner_hsAdjoint_left _ _
      _ = ⟪(sandwichBosonPoly ket Llin 1 T : ComplexHSOp F), σ.toHilbertSchmidtOp⟫_ℂ := by
            rw [← coe_complexCoreStar, hσhs, complexCoreStar_sandwichBosonPoly, hLlin_star,
              bosonPolyStar_one, complexCoreStar_toComplexCore]
      _ = _ := (inner_conj_symm _ _).symm
  let zA := ⟪σ.toHilbertSchmidtOp,
    (sandwichBosonPoly ket (bpAnnihil * bpMat B) 1 T : ComplexHSOp F)⟫_ℂ
  let zB := ⟪σ.toHilbertSchmidtOp,
    (sandwichBosonPoly ket (bpCreate * bpMat B.conjTranspose) 1 T : ComplexHSOp F)⟫_ℂ
  have hre : (⟪σ.toHilbertSchmidtOp,
      (((-Complex.I) • (sandwichBosonPoly ket Llin 1 T - sandwichBosonPoly ket 1 Llin T) :
        finiteRankComplexCore ket) : ComplexHSOp F)⟫_ℂ).re =
      2 * (zA - starRingEnd ℂ zB).im := by
    rw [Submodule.coe_smul_of_tower, Submodule.coe_sub, inner_smul_right, inner_sub_right, hconj,
      show ⟪σ.toHilbertSchmidtOp, (sandwichBosonPoly ket Llin 1 T : ComplexHSOp F)⟫_ℂ = zA + zB by
        simp [zA, zB, Llin, sandwichBosonPoly_add_left, inner_add_right]]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im,
      Complex.I_im, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]; ring
  have hzA : zA = ∑ m ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
      ∑ s : SpinSign, ∑ s' : SpinSign, ∑ r : SpinSign,
        ((tentWeight M (m + 1) * tentWeight M n' : ℝ) : ℂ) *
          ((Real.sqrt (m + 1 : ℝ) : ℂ) * B r.toFin s.toFin) *
          matrixEntry ket σ (m + 1) s n' s' * matrixEntry ket σ n' s' m r := by
    dsimp only [zA, T]; rw [inner_sandwichBosonPoly_tentCutoffCore, bosonPolyStar_one, map_one]
    simp only [one_apply_eq_self]
    have hrange : 2 * M = (2 * M - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hrange]
    rw [Finset.sum_range_succ']
    conv_lhs => rhs; rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [evalBosonPoly_bpAnnihil, annihilOp_basisKetMem_zero]]
    rw [add_zero]; conv_rhs => arg 1; rw [hrange]
    rw [Finset.sum_range_succ]
    conv_rhs => rhs; rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [← hrange, tentWeight_eq_zero_of_ge hM le_rfl]]
    rw [add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n' _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [map_mul, evalBosonPoly_bpAnnihil, evalBosonPoly_bpMat, mul_apply_eq_comp,
      spinMatOp_basisKetMem, map_sum, Submodule.coe_sum, map_sum, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, annihilOp_basisKetMem_succ, smul_smul, Submodule.coe_smul_of_tower,
        coe_basisKetMem, coe_basisKetMem, map_smul, inner_smul_right, ← matrixEntry_eq_inner]
      ring
  have hzB_conj : starRingEnd ℂ zB = ∑ m ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
      ∑ s : SpinSign, ∑ s' : SpinSign, ∑ r : SpinSign,
        ((tentWeight M m * tentWeight M n' : ℝ) : ℂ) *
          ((Real.sqrt (m + 1 : ℝ) : ℂ) * B r.toFin s.toFin) *
          matrixEntry ket σ (m + 1) s n' s' * matrixEntry ket σ n' s' m r := by
    dsimp only [zB, T]; rw [inner_sandwichBosonPoly_tentCutoffCore, bosonPolyStar_one, map_one]
    simp only [one_apply_eq_self]
    simp_rw [map_mul, evalBosonPoly_bpCreate, evalBosonPoly_bpMat, mul_apply_eq_comp,
      spinMatOp_basisKetMem, map_sum, map_smul, createOp_basisKetMem, smul_smul,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_basisKetMem, map_sum, map_smul,
      inner_sum, inner_smul_right, ← matrixEntry_eq_inner, Finset.mul_sum]
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    conv_lhs => arg 2; ext s; arg 2; ext s'; arg 2; ext r; rw [show
      starRingEnd ℂ (B.conjTranspose r.toFin s.toFin) = B s.toFin r.toFin by
      simp [Matrix.conjTranspose_apply], star_matrixEntry, star_matrixEntry]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  have hdiff : zA - starRingEnd ℂ zB = ∑ m ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
      ∑ s : SpinSign, ∑ s' : SpinSign, ∑ r : SpinSign,
        (((tentWeight M (m + 1) - tentWeight M m) * tentWeight M n' *
            Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) *
          B r.toFin s.toFin * matrixEntry ket σ (m + 1) s n' s' * matrixEntry ket σ n' s' m r := by
    rw [hzA, hzB_conj]; simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n' _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦
      Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
  let KB : ℝ := ∑ r : SpinSign, ∑ s : SpinSign, ‖B r.toFin s.toFin‖
  have hKB0 : 0 ≤ KB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hKB (r s : SpinSign) : ‖B r.toFin s.toFin‖ ≤ KB :=
    (Finset.single_le_sum (fun (b : SpinSign) _ ↦ norm_nonneg (B r.toFin b.toFin))
      (Finset.mem_univ s)).trans (Finset.single_le_sum (fun (a : SpinSign) _ ↦
        Finset.sum_nonneg fun (b : SpinSign) _ ↦ norm_nonneg (B a.toFin b.toFin))
        (Finset.mem_univ r))
  have hterm (m n' : ℕ) (s s' r : SpinSign) :
      ‖(((tentWeight M (m + 1) - tentWeight M m) * tentWeight M n' *
          Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * B r.toFin s.toFin *
          matrixEntry ket σ (m + 1) s n' s' * matrixEntry ket σ n' s' m r‖ ≤
        (KB * Real.sqrt (2 / (M : ℝ)) * 2⁻¹) *
          (‖matrixEntry ket σ (m + 1) s n' s'‖ ^ 2 + ‖matrixEntry ket σ m r n' s'‖ ^ 2) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hw : |tentWeight M n'| ≤ 1 :=
      (abs_of_nonneg (tentWeight_nonneg _ _)).symm ▸ tentWeight_le_one _ _
    have hgrad : |tentWeight M (m + 1) - tentWeight M m| * |tentWeight M n'| *
        Real.sqrt (m + 1 : ℝ) ≤ Real.sqrt (2 / (M : ℝ)) := by
      calc _ ≤ |tentWeight M (m + 1) - tentWeight M m| * 1 * Real.sqrt (m + 1 : ℝ) := by gcongr
        _ = Real.sqrt (m + 1 : ℝ) * |tentWeight M (m + 1) - tentWeight M m| := by ring
        _ ≤ Real.sqrt (2 / (M : ℝ)) := sqrt_mul_abs_tentWeight_diff_le hM m
    have ham : ‖matrixEntry ket σ (m + 1) s n' s'‖ * ‖matrixEntry ket σ n' s' m r‖ ≤
        (‖matrixEntry ket σ (m + 1) s n' s'‖ ^ 2 + ‖matrixEntry ket σ m r n' s'‖ ^ 2) / 2 := by
      rw [matrixEntry_symm ket σ m r n' s', Complex.norm_conj]
      linarith [two_mul_le_add_sq ‖matrixEntry ket σ (m + 1) s n' s'‖
        ‖matrixEntry ket σ m r n' s'‖]
    calc _ = (|tentWeight M (m + 1) - tentWeight M m| * |tentWeight M n'| *
            Real.sqrt (m + 1 : ℝ) * ‖B r.toFin s.toFin‖) *
            (‖matrixEntry ket σ (m + 1) s n' s'‖ * ‖matrixEntry ket σ n' s' m r‖) := by ring
      _ ≤ (Real.sqrt (2 / (M : ℝ)) * KB) * ((‖matrixEntry ket σ (m + 1) s n' s'‖ ^ 2 +
            ‖matrixEntry ket σ m r n' s'‖ ^ 2) / 2) :=
          mul_le_mul (mul_le_mul hgrad (hKB r s) (norm_nonneg _) (by positivity)) ham
            (by positivity) (by positivity)
      _ = _ := by ring
  have hnorm_sum : ‖zA - starRingEnd ℂ zB‖ ≤ ∑ m ∈ Finset.range (2 * M),
      ∑ n' ∈ Finset.range (2 * M), ∑ s : SpinSign, ∑ s' : SpinSign, ∑ r : SpinSign,
        (KB * Real.sqrt (2 / (M : ℝ)) * 2⁻¹) *
          (‖matrixEntry ket σ (m + 1) s n' s'‖ ^ 2 + ‖matrixEntry ket σ m r n' s'‖ ^ 2) :=
    hdiff ▸ (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ hterm m n' s s' r)))))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hnorm_sum
  have hsum1 : (∑ m ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
      ∑ s : SpinSign, ∑ s' : SpinSign, ∑ _r : SpinSign,
        ‖matrixEntry ket σ (m + 1) s n' s'‖ ^ 2) ≤ 2 * ‖σ‖ ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, card_spinSign, nsmul_eq_mul, Nat.cast_ofNat,
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_normSq_range_shift_le ket σ (2 * M) 1) (by positivity)
  have hsum2 : (∑ m ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
      ∑ _s : SpinSign, ∑ s' : SpinSign, ∑ r : SpinSign,
        ‖matrixEntry ket σ m r n' s'‖ ^ 2) ≤ 2 * ‖σ‖ ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, card_spinSign, nsmul_eq_mul, Nat.cast_ofNat,
      ← Finset.mul_sum, fun m n' ↦ Finset.sum_comm (s := (Finset.univ : Finset SpinSign))
        (t := (Finset.univ : Finset SpinSign)) (f := fun s' r ↦ ‖matrixEntry ket σ m r n' s'‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (by simpa using sum_normSq_range_shift_le ket σ (2 * M) 0)
      (by positivity)
  rw [hre, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * |(zA - starRingEnd ℂ zB).im|
      ≤ 2 * ‖zA - starRingEnd ℂ zB‖ := by gcongr; exact Complex.abs_im_le_norm _
    _ ≤ 2 * (2 * KB * ‖σ‖ ^ 2 * Real.sqrt (2 / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (hnorm_sum.trans ((mul_le_mul_of_nonneg_left
          (add_le_add hsum1 hsum2) (by positivity)).trans_eq (by ring))) (by positivity)
    _ = 4 * KB * ‖σ‖ ^ 2 * Real.sqrt (2 / (M : ℝ)) := by ring

private lemma smul_sub_sum_diag_liouvillian {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (L : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) (T : finiteRankComplexCore ket) :
    (-Complex.I) •
        (((L.map fun km ↦ (bpNumber ^ km.1) * bpMat km.2).map
            fun Q ↦ sandwichBosonPoly ket Q 1 T).sum -
          ((L.map fun km ↦ (bpNumber ^ km.1) * bpMat km.2).map
            fun R ↦ sandwichBosonPoly ket 1 R T).sum) =
      (L.map fun km ↦ (-Complex.I) •
          (sandwichBosonPoly ket ((bpNumber ^ km.1) * bpMat km.2) 1 T -
            sandwichBosonPoly ket 1 ((bpNumber ^ km.1) * bpMat km.2) T)).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, add_sub_add_comm, smul_add, ih]

private lemma liouvillian_split_physicalJCPoly {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (Hdiag : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) (B' : Matrix (Fin 2) (Fin 2) ℂ)
    (T : finiteRankComplexCore ket) :
    (-Complex.I) • (sandwichBosonPoly ket (physicalJCPoly Hdiag B') 1 T -
        sandwichBosonPoly ket 1 (physicalJCPoly Hdiag B') T) =
      (Hdiag.map fun km ↦ (-Complex.I) •
          (sandwichBosonPoly ket ((bpNumber ^ km.1) * bpMat km.2) 1 T -
            sandwichBosonPoly ket 1 ((bpNumber ^ km.1) * bpMat km.2) T)).sum +
        (-Complex.I) •
          (sandwichBosonPoly ket (bpAnnihil * bpMat B' + bpCreate * bpMat B'.conjTranspose) 1 T -
            sandwichBosonPoly ket 1
              (bpAnnihil * bpMat B' + bpCreate * bpMat B'.conjTranspose) T) := by
  rw [physicalJCPoly, sandwichBosonPoly_add_left, sandwichBosonPoly_add_right,
    LinearMap.add_apply, LinearMap.add_apply, sandwichBosonPoly_list_sum_left,
    sandwichBosonPoly_list_sum_right, add_sub_add_comm, smul_add,
    smul_sub_sum_diag_liouvillian ket Hdiag T]

private lemma inner_sum_diag_liouvillian_eq_zero {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (σ : HermitianHS F)
    (L : List (ℕ × Matrix (Fin 2) (Fin 2) ℂ)) (hL : ∀ km ∈ L, km.2.IsHermitian) :
    ⟪σ.toHilbertSchmidtOp,
        ((L.map fun km ↦ (-Complex.I) •
          (sandwichBosonPoly ket ((bpNumber ^ km.1) * bpMat km.2) 1
              (toComplexCore ket (tentCutoffCore ket N σ)) -
            sandwichBosonPoly ket 1 ((bpNumber ^ km.1) * bpMat km.2)
              (toComplexCore ket (tentCutoffCore ket N σ)))).sum :
          ComplexHSOp F)⟫_ℂ = 0 := by
  induction L with
  | nil => simp
  | cons km _ ih =>
    rw [List.map_cons, List.sum_cons, Submodule.coe_add, inner_add_right,
      Submodule.coe_smul_of_tower, Submodule.coe_sub, inner_smul_right, inner_sub_right,
      inner_liouvillian_diag_tentCutoffCore_eq_zero ket N σ km.1 (hL km (List.mem_cons_self ..)),
      sub_self, mul_zero, zero_add]
    exact ih fun x hx ↦ hL x (List.mem_cons_of_mem km hx)

/-- The Liouvillian pairing $\langle \sigma, K \rho_{N+1} \rangle_{\mathrm{HS}}$ tends to `0`
as `N → ∞` for every physical Jaynes–Cummings pumping operator `Ae`. -/
theorem tendsto_inner_liouvillianOnCore_tentCutoffCore {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) (hAe : IsPhysicalJCPumping ket Ae)
    (σ : HermitianHS F) :
    Filter.Tendsto (fun N : ℕ ↦
        ⟪σ, liouvillianOnCore ket ωc ωa p Ae hAe.isPolynomialPumping hAe.isSymmetricPumping
          (tentCutoffCore ket (N + 1) σ)⟫_ℝ)
      Filter.atTop (nhds 0) := by
  obtain ⟨Hdiag, B', P, hHdiag, hP, hJC⟩ := exists_physicalDecomp_jcHamiltonianPoly hAe ωc ωa p
  let C : ℝ := 4 * (∑ r : SpinSign, ∑ s : SpinSign, ‖B' r.toFin s.toFin‖) * ‖σ‖ ^ 2
  have hbound (N : ℕ) :
      ‖⟪σ, liouvillianOnCore ket ωc ωa p Ae hAe.isPolynomialPumping hAe.isSymmetricPumping
          (tentCutoffCore ket (N + 1) σ)⟫_ℝ‖ ≤
        C * Real.sqrt (2 / ((N + 1 : ℕ) : ℝ)) := by
    let T := toComplexCore ket (tentCutoffCore ket (N + 1) σ)
    have hK := toHilbertSchmidtOp_liouvillianOnCore_eq ket ωc ωa p Ae hAe.isPolynomialPumping
      hAe.isSymmetricPumping hP (tentCutoffCore ket (N + 1) σ)
    rw [Real.norm_eq_abs, HermitianHS.inner_def, hK, hJC,
      liouvillian_split_physicalJCPoly ket Hdiag B' T, Submodule.coe_add, inner_add_right,
      inner_sum_diag_liouvillian_eq_zero ket (N + 1) σ Hdiag hHdiag, zero_add]
    exact abs_re_liouvillian_linear_tentCutoffCore_le ket (Nat.succ_pos N) σ B'
  exact squeeze_zero_norm hbound (by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.continuousAt.tendsto).comp
        (((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun N ↦ by simp)).const_mul C)

end LiouvillianLimit

section DissipatorBounds

private def boxSum (M : ℕ) (f : ℕ → ℕ → SpinSign → SpinSign → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
    ∑ s : SpinSign, ∑ s' : SpinSign, f n n' s s'

private lemma boxSum_add (M : ℕ) (f g : ℕ → ℕ → SpinSign → SpinSign → ℝ) :
    boxSum M f + boxSum M g = boxSum M (fun n n' s s' ↦ f n n' s s' + g n n' s s') := by
  simp only [boxSum, ← Finset.sum_add_distrib]

private lemma boxSum_sub (M : ℕ) (f g : ℕ → ℕ → SpinSign → SpinSign → ℝ) :
    boxSum M f - boxSum M g = boxSum M (fun n n' s s' ↦ f n n' s s' - g n n' s s') := by
  simp only [boxSum, ← Finset.sum_sub_distrib]

private lemma boxSum_mul (M : ℕ) (c : ℝ) (f : ℕ → ℕ → SpinSign → SpinSign → ℝ) :
    c * boxSum M f = boxSum M (fun n n' s s' ↦ c * f n n' s s') := by
  simp only [boxSum, Finset.mul_sum]

private lemma boxSum_neg (M : ℕ) (f : ℕ → ℕ → SpinSign → SpinSign → ℝ) :
    -boxSum M f = boxSum M (fun n n' s s' ↦ -f n n' s s') := by
  simp only [boxSum, ← Finset.sum_neg_distrib]

private lemma boxSum_le {M : ℕ} {f g : ℕ → ℕ → SpinSign → SpinSign → ℝ}
    (h : ∀ n ∈ Finset.range (2 * M), ∀ n' ∈ Finset.range (2 * M),
      ∀ s s' : SpinSign, f n n' s s' ≤ g n n' s s') : boxSum M f ≤ boxSum M g :=
  Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun n' hn' ↦
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ h n hn n' hn' s s'

private lemma boxSum_nonpos {M : ℕ} {f : ℕ → ℕ → SpinSign → SpinSign → ℝ}
    (h : ∀ n ∈ Finset.range (2 * M), ∀ n' ∈ Finset.range (2 * M),
      ∀ s s' : SpinSign, f n n' s s' ≤ 0) : boxSum M f ≤ 0 :=
  Finset.sum_nonpos fun n hn ↦ Finset.sum_nonpos fun n' hn' ↦
    Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun s' _ ↦ h n hn n' hn' s s'

private lemma boxSum_congr {M : ℕ} {f g : ℕ → ℕ → SpinSign → SpinSign → ℝ}
    (h : ∀ n ∈ Finset.range (2 * M), ∀ n' ∈ Finset.range (2 * M),
      ∀ s s' : SpinSign, f n n' s s' = g n n' s s') : boxSum M f = boxSum M g :=
  Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun n' hn' ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ h n hn n' hn' s s'

private lemma boxSum_pred_le_boxSum {M : ℕ} (hM : 1 ≤ M)
    {f : ℕ → ℕ → SpinSign → SpinSign → ℝ} (hf : ∀ k k' s s', 0 ≤ f k k' s s') :
    (∑ k ∈ Finset.range (2 * M - 1), ∑ k' ∈ Finset.range (2 * M - 1),
      ∑ s : SpinSign, ∑ s' : SpinSign, f k k' s s') ≤ boxSum M f := by
  have hsub : Finset.range (2 * M - 1) ⊆ Finset.range (2 * M) := Finset.range_mono (by omega)
  have hnn : ∀ k k', 0 ≤ ∑ s : SpinSign, ∑ s' : SpinSign, f k k' s s' := fun k k' ↦
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ hf k k' s s'
  exact (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub fun k' _ _ ↦
    hnn k k').trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
    Finset.sum_nonneg fun k' _ ↦ hnn k k')

private lemma sum_range_pred_succ_le_boxSum {M : ℕ} (hM : 1 ≤ M)
    {f : ℕ → ℕ → SpinSign → SpinSign → ℝ} (hf : ∀ n n' s s', 0 ≤ f n n' s s') :
    (∑ k ∈ Finset.range (2 * M - 1), ∑ k' ∈ Finset.range (2 * M - 1),
      ∑ s : SpinSign, ∑ s' : SpinSign, f (k + 1) (k' + 1) s s') ≤ boxSum M f := by
  have hM2 : 2 * M = (2 * M - 1) + 1 := by omega
  have hnn : ∀ n n', 0 ≤ ∑ s : SpinSign, ∑ s' : SpinSign, f n n' s s' := fun n n' ↦
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ hf n n' s s'
  calc _ ≤ ∑ k ∈ Finset.range (2 * M - 1), ∑ n' ∈ Finset.range (2 * M),
          ∑ s : SpinSign, ∑ s' : SpinSign, f (k + 1) n' s s' := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        conv_rhs => rw [hM2, Finset.sum_range_succ']
        linarith [hnn (k + 1) 0]
    _ ≤ boxSum M f := by
        change _ ≤ ∑ n ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
          ∑ s : SpinSign, ∑ s' : SpinSign, f n n' s s'
        conv_rhs => arg 1; rw [hM2]
        rw [Finset.sum_range_succ']
        linarith [Finset.sum_nonneg fun n' (_ : n' ∈ Finset.range (2 * M)) ↦ hnn 0 n']

private lemma re_tent_diag_entry (w c : ℝ) (z : ℂ) :
    ((w : ℂ) * z * ((c : ℂ) * starRingEnd ℂ z)).re = c * w * ‖z‖ ^ 2 := by
  have hm := Complex.mul_conj z; rw [Complex.normSq_eq_norm_sq] at hm
  rw [show (w : ℂ) * z * ((c : ℂ) * starRingEnd ℂ z) =
      ((w * c : ℝ) : ℂ) * (z * starRingEnd ℂ z) by push_cast; ring, hm]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring

private lemma re_inner_sandwich_diag_left_tentCutoffCore {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) {P : BosonPoly} {c : ℕ → ℝ}
    (hP : ∀ n s, evalBosonPoly ket P (basisKetMem ket n s) = (c n : ℂ) • basisKetMem ket n s)
    (M : ℕ) (σ : HermitianHS F) :
    (⟪σ.toHilbertSchmidtOp,
        (sandwichBosonPoly ket P 1 (toComplexCore ket (tentCutoffCore ket M σ)) :
          ComplexHSOp F)⟫_ℂ).re =
      boxSum M fun n n' s s' ↦
        c n * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2 := by
  rw [inner_sandwichBosonPoly_tentCutoffCore, bosonPolyStar_one, map_one, Complex.re_sum]
  simp only [one_apply_eq_self, hP, Submodule.coe_smul_of_tower, coe_basisKetMem, map_smul,
    inner_smul_right, Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
      rw [← matrixEntry_eq_inner, matrixEntry_symm ket σ n s n' s', re_tent_diag_entry]; ring

private lemma re_inner_sandwich_diag_right_tentCutoffCore {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) {P : BosonPoly} {c : ℕ → ℝ}
    (hstar : bosonPolyStar P = P)
    (hP : ∀ n s, evalBosonPoly ket P (basisKetMem ket n s) = (c n : ℂ) • basisKetMem ket n s)
    (M : ℕ) (σ : HermitianHS F) :
    (⟪σ.toHilbertSchmidtOp,
        (sandwichBosonPoly ket 1 P (toComplexCore ket (tentCutoffCore ket M σ)) :
          ComplexHSOp F)⟫_ℂ).re =
      boxSum M fun n n' s s' ↦
        c n' * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2 := by
  rw [inner_sandwichBosonPoly_tentCutoffCore, hstar, map_one, Complex.re_sum]
  simp only [one_apply_eq_self, hP, Submodule.coe_smul_of_tower, coe_basisKetMem,
    inner_smul_left, Complex.conj_ofReal, Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
      rw [← matrixEntry_eq_inner, matrixEntry_symm ket σ n s n' s', re_tent_diag_entry]; ring

private lemma re_inner_tentCutoffCore_self {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (M : ℕ) (σ : HermitianHS F) :
    (⟪σ.toHilbertSchmidtOp,
        (toComplexCore ket (tentCutoffCore ket M σ) : ComplexHSOp F)⟫_ℂ).re =
      boxSum M fun n n' s s' ↦
        tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2 := by
  rw [inner_tentCutoffCore_self_complex, Complex.re_sum]
  simp only [Complex.re_sum, Complex.ofReal_re]; rfl

private lemma evalBosonPoly_bpAnnihil_mul_bpCreate {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    evalBosonPoly ket (bpAnnihil * bpCreate) (basisKetMem ket n s) =
      ((n + 1 : ℝ) : ℂ) • basisKetMem ket n s := by
  rw [map_mul, evalBosonPoly_bpAnnihil, evalBosonPoly_bpCreate, mul_apply_eq_comp,
    createOp_basisKetMem, map_smul, annihilOp_basisKetMem_succ, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

private lemma tent_amgm_bound (w : ℝ) (hw : 0 ≤ w) (n n' : ℕ) (z₁ z₂ : ℂ) :
    w * Real.sqrt (n + 1 : ℝ) * Real.sqrt (n' + 1 : ℝ) * (z₁ * starRingEnd ℂ z₂).re ≤
      (n + n' + 2 : ℝ) / 4 * w * ‖z₁‖ ^ 2 + (n + n' + 2 : ℝ) / 4 * w * ‖z₂‖ ^ 2 := by
  have h1 := re_mul_conj_le z₁ z₂
  have h2 := sqrt_succ_mul_sqrt_succ_le n n'
  calc w * Real.sqrt (n + 1 : ℝ) * Real.sqrt (n' + 1 : ℝ) * (z₁ * starRingEnd ℂ z₂).re
      ≤ w * (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n' + 1 : ℝ)) * ((‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2) := by
        rw [mul_assoc w]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hw (by positivity))
    _ ≤ w * ((n + n' + 2 : ℝ) / 2) * ((‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2) := by gcongr
    _ = _ := by ring

private lemma re_inner_sandwich_annihil_create_le {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) {M : ℕ} (hM : 1 ≤ M)
    (σ : HermitianHS F) :
    (⟪σ.toHilbertSchmidtOp,
        (sandwichBosonPoly ket bpAnnihil bpCreate
          (toComplexCore ket (tentCutoffCore ket M σ)) : ComplexHSOp F)⟫_ℂ).re ≤
      boxSum M fun n n' s s' ↦
        (n + n' + 1 : ℝ) / 2 * tentWeight M n * tentWeight M n' *
          ‖matrixEntry ket σ n s n' s'‖ ^ 2 := by
  have hM2 : 2 * M = (2 * M - 1) + 1 := by omega
  have hcx : ⟪σ.toHilbertSchmidtOp,
      (sandwichBosonPoly ket bpAnnihil bpCreate
        (toComplexCore ket (tentCutoffCore ket M σ)) : ComplexHSOp F)⟫_ℂ =
      ∑ k ∈ Finset.range (2 * M - 1), ∑ k' ∈ Finset.range (2 * M - 1),
        ∑ s : SpinSign, ∑ s' : SpinSign,
          ((tentWeight M (k + 1) * tentWeight M (k' + 1) * Real.sqrt (k + 1 : ℝ) *
              Real.sqrt (k' + 1 : ℝ) : ℝ) : ℂ) *
            (matrixEntry ket σ (k + 1) s (k' + 1) s' *
              starRingEnd ℂ (matrixEntry ket σ k s k' s')) := by
    rw [inner_sandwichBosonPoly_tentCutoffCore, bosonPolyStar_bpCreate]
    conv_lhs => arg 1; rw [hM2]
    rw [Finset.sum_range_succ']
    conv_lhs => rhs; rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [evalBosonPoly_bpAnnihil, annihilOp_basisKetMem_zero]]
    rw [add_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => arg 1; rw [hM2]
    rw [Finset.sum_range_succ']
    conv_lhs => rhs; rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [evalBosonPoly_bpAnnihil, annihilOp_basisKetMem_zero]]
    rw [add_zero]; exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun s' _ ↦ by
        rw [evalBosonPoly_bpAnnihil, annihilOp_basisKetMem_succ, annihilOp_basisKetMem_succ,
          Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, coe_basisKetMem,
          coe_basisKetMem, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← matrixEntry_eq_inner, matrixEntry_symm ket σ k s k' s']; push_cast; ring
  rw [hcx, Complex.re_sum]; simp_rw [Complex.re_sum, Complex.re_ofReal_mul]
  let f1 (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    (n + n' : ℝ) / 4 * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2
  let f2 (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    (n + n' + 2 : ℝ) / 4 * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2
  have hnn : ∀ {c : ℕ → ℕ → ℝ}, (∀ n n', 0 ≤ c n n') → ∀ n n' s s',
      0 ≤ c n n' * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2 :=
    fun hc n n' s s' ↦ mul_nonneg (mul_nonneg (mul_nonneg (hc n n')
      (tentWeight_nonneg _ _)) (tentWeight_nonneg _ _)) (sq_nonneg _)
  calc _ ≤ (∑ k ∈ Finset.range (2 * M - 1), ∑ k' ∈ Finset.range (2 * M - 1),
          ∑ s : SpinSign, ∑ s' : SpinSign, f1 (k + 1) (k' + 1) s s') +
        (∑ k ∈ Finset.range (2 * M - 1), ∑ k' ∈ Finset.range (2 * M - 1),
          ∑ s : SpinSign, ∑ s' : SpinSign,
            (k + k' + 2 : ℝ) / 4 * tentWeight M (k + 1) * tentWeight M (k' + 1) *
              ‖matrixEntry ket σ k s k' s'‖ ^ 2) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun k' _ ↦
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
        have hbd := tent_amgm_bound (tentWeight M (k + 1) * tentWeight M (k' + 1))
          (mul_nonneg (tentWeight_nonneg _ _) (tentWeight_nonneg _ _)) k k'
          (matrixEntry ket σ (k + 1) s (k' + 1) s') (matrixEntry ket σ k s k' s')
        calc _ ≤ _ := by simpa [mul_assoc] using hbd
          _ = _ := by dsimp only [f1]; push_cast; ring
    _ ≤ boxSum M f1 + boxSum M f2 := by
        refine add_le_add (sum_range_pred_succ_le_boxSum hM (f := f1) (hnn fun _ _ ↦ by
            positivity))
          ((Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun k' _ ↦
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_).trans
            (boxSum_pred_le_boxSum hM (f := f2) (hnn fun _ _ ↦ by positivity)))
        have hw := mul_le_mul (tentWeight_antitone hM k) (tentWeight_antitone hM k')
          (tentWeight_nonneg _ _) (tentWeight_nonneg _ _)
        calc _ = ((k + k' + 2 : ℝ) / 4 * ‖matrixEntry ket σ k s k' s'‖ ^ 2) *
                (tentWeight M (k + 1) * tentWeight M (k' + 1)) := by ring
          _ ≤ ((k + k' + 2 : ℝ) / 4 * ‖matrixEntry ket σ k s k' s'‖ ^ 2) *
                (tentWeight M k * tentWeight M k') :=
              mul_le_mul_of_nonneg_left hw (mul_nonneg (by positivity) (sq_nonneg _))
          _ = f2 k k' s s' := by dsimp only [f2]; ring
    _ = _ := by rw [boxSum_add]; exact boxSum_congr fun n _ n' _ s s' ↦ by dsimp only [f1, f2]; ring

private lemma re_inner_basicDissipator_sub_smul_tentCutoffCore_nonpos
    {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 1 / 2 ≤ c) (σ : HermitianHS F) :
    (⟪σ.toHilbertSchmidtOp,
        ((basicDissipator ket (toComplexCore ket (tentCutoffCore ket M σ)) -
          (c : ℂ) • toComplexCore ket (tentCutoffCore ket M σ) :
          finiteRankComplexCore ket) : ComplexHSOp F)⟫_ℂ).re ≤ 0 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hnum : ∀ n s, evalBosonPoly ket bpNumber (basisKetMem ket n s) =
      ((n : ℝ) : ℂ) • basisKetMem ket n s := fun n s ↦ by
    rw [evalBosonPoly_bpNumber, numberOp_basisKetMem, Complex.ofReal_natCast]
  rw [basicDissipator_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, hhalf]
  simp only [Complex.sub_re, Complex.re_ofReal_mul]
  rw [re_inner_sandwich_diag_left_tentCutoffCore ket hnum M σ,
    re_inner_sandwich_diag_right_tentCutoffCore ket bosonPolyStar_bpNumber hnum M σ,
    re_inner_tentCutoffCore_self ket M σ]
  refine (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
    (re_inner_sandwich_annihil_create_le ket hM σ) _) _) _).trans ?_
  simp only [boxSum_mul, boxSum_sub]
  refine boxSum_nonpos fun n _ n' _ s s' ↦ ?_
  calc _ = (1 / 2 - c) * (tentWeight M n * tentWeight M n' *
          ‖matrixEntry ket σ n s n' s'‖ ^ 2) := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg (mul_nonneg (tentWeight_nonneg _ _) (tentWeight_nonneg _ _)) (sq_nonneg _))

/-- For the shifted basic dissipator `D₁ - c I` (`1 / 2 ≤ c`), the cutoff pairing
`⟪σ, (D₁ - c I) ρ_N⟫_ℝ ≤ 0` holds unconditionally for every `1 ≤ N`. -/
theorem inner_shiftedBasicDissipator_tentCutoffCore_nonpos {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) {c : ℝ}
    (hD2 : IsSymmetricDissipator ket (shiftedBasicDissipator ket c)) (hc : 1 / 2 ≤ c)
    {N : ℕ} (hN : 1 ≤ N) (σ : HermitianHS F) :
    ⟪σ, dissipatorOnCore ket (shiftedBasicDissipator ket c) hD2
      (tentCutoffCore ket N σ)⟫_ℝ ≤ 0 := by
  rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore, shiftedBasicDissipator_apply]
  exact re_inner_basicDissipator_sub_smul_tentCutoffCore_nonpos ket hN hc σ

private lemma boxSum_tent_succ_eq_pred {M : ℕ} (hM : 1 ≤ M)
    (g : ℕ → ℕ → SpinSign → SpinSign → ℝ) :
    boxSum M (fun k k' s s' ↦ tentWeight M (k + 1) * tentWeight M (k' + 1) * g k k' s s') =
      ∑ k ∈ Finset.range (2 * M - 1), ∑ k' ∈ Finset.range (2 * M - 1),
        ∑ s : SpinSign, ∑ s' : SpinSign,
          tentWeight M (k + 1) * tentWeight M (k' + 1) * g k k' s s' := by
  have hM2 : 2 * M = (2 * M - 1) + 1 := by omega
  have hw0 : tentWeight M ((2 * M - 1) + 1) = 0 := hM2 ▸ tentWeight_eq_zero_of_ge hM le_rfl
  rw [boxSum]; conv_lhs => arg 1; rw [hM2]
  rw [Finset.sum_range_succ]
  conv_lhs => rhs; rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [hw0]]
  rw [add_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => arg 1; rw [hM2]
  rw [Finset.sum_range_succ]
  conv_lhs => rhs; rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hw0]]
  rw [add_zero]

private lemma tentWeight_prod_sub_succ_le {M : ℕ} (hM : 1 ≤ M) {k k' : ℕ}
    (hk : k < 2 * M) (hk' : k' < 2 * M) :
    (k + k' + 2 : ℝ) / 4 *
        (tentWeight M k * tentWeight M k' - tentWeight M (k + 1) * tentWeight M (k' + 1)) ≤
      if M < max (k + 1) (k' + 1) then 2 else 0 := by
  by_cases hmax : M < max (k + 1) (k' + 1)
  · simp only [hmax, ↓reduceIte]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hcoeff : (k + k' + 2 : ℝ) / 4 ≤ (M : ℝ) := by
      have : (k : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast hk
      have : (k' : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast hk'
      linarith
    have hd1 : tentWeight M k - tentWeight M (k + 1) ≤ 1 / (M : ℝ) :=
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (abs_tentWeight_succ_sub_le hM k))
    have hd2 : tentWeight M k' - tentWeight M (k' + 1) ≤ 1 / (M : ℝ) :=
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (abs_tentWeight_succ_sub_le hM k'))
    have h1 := (mul_le_mul_of_nonneg_right hd1 (tentWeight_nonneg M k')).trans
      (mul_le_of_le_one_right (by positivity) (tentWeight_le_one M k'))
    have h2 := (mul_le_mul_of_nonneg_left hd2 (tentWeight_nonneg M (k + 1))).trans
      (mul_le_of_le_one_left (by positivity) (tentWeight_le_one M (k + 1)))
    have hwdiff : tentWeight M k * tentWeight M k' -
        tentWeight M (k + 1) * tentWeight M (k' + 1) ≤ 2 / (M : ℝ) := by
      calc _ = (tentWeight M k - tentWeight M (k + 1)) * tentWeight M k' +
              tentWeight M (k + 1) * (tentWeight M k' - tentWeight M (k' + 1)) := by ring
        _ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add h1 h2
        _ = 2 / (M : ℝ) := by ring
    have h0 := sub_nonneg.mpr (mul_le_mul (tentWeight_antitone hM k) (tentWeight_antitone hM k')
      (tentWeight_nonneg _ _) (tentWeight_nonneg _ _))
    calc _ ≤ (M : ℝ) * (2 / (M : ℝ)) := mul_le_mul hcoeff hwdiff h0 hMpos.le
      _ = 2 := by field_simp [hMpos.ne']
  · simp only [hmax, ↓reduceIte]
    have h1 : k + 1 ≤ M := le_trans (le_max_left _ _) (not_lt.mp hmax)
    have h2 : k' + 1 ≤ M := le_trans (le_max_right _ _) (not_lt.mp hmax)
    rw [tentWeight_eq_one_of_le (by omega : k ≤ M), tentWeight_eq_one_of_le (by omega : k' ≤ M),
      tentWeight_eq_one_of_le h1, tentWeight_eq_one_of_le h2]; simp

private lemma sum_shift_if_le_tsum {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (M : ℕ) (σ : HermitianHS F) :
    boxSum M (fun k k' s s' ↦
        if M < max (k + 1) (k' + 1) then ‖matrixEntry ket σ (k + 1) s (k' + 1) s'‖ ^ 2 else 0) ≤
      ∑' q : (ℕ × SpinSign) × (ℕ × SpinSign),
        if M < max q.1.1 q.2.1 then ‖matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 else 0 := by
  classical
  let g : (ℕ × SpinSign) × (ℕ × SpinSign) → ℝ := fun q ↦
    if M < max q.1.1 q.2.1 then ‖matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 else 0
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun q ↦ by dsimp only [g]; split_ifs <;> positivity)
    (fun q ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
    (summable_matrixEntry_norm_sq ket σ)
  let S := (Finset.range (2 * M) ×ˢ Finset.range (2 * M)) ×ˢ
    ((Finset.univ : Finset SpinSign) ×ˢ (Finset.univ : Finset SpinSign))
  let φ : (ℕ × ℕ) × (SpinSign × SpinSign) → (ℕ × SpinSign) × (ℕ × SpinSign) :=
    fun x ↦ ((x.1.1 + 1, x.2.1), (x.1.2 + 1, x.2.2))
  have hinj : Function.Injective φ := fun a b h ↦ Prod.ext
    (Prod.ext (Nat.succ.inj (congrArg (fun z ↦ z.1.1) h))
      (Nat.succ.inj (congrArg (fun z ↦ z.2.1) h)))
    (Prod.ext (congrArg (fun z ↦ z.1.2) h) (congrArg (fun z ↦ z.2.2) h))
  rw [show boxSum M (fun k k' s s' ↦
        if M < max (k + 1) (k' + 1) then ‖matrixEntry ket σ (k + 1) s (k' + 1) s'‖ ^ 2 else 0) =
      ∑ x ∈ S, g (φ x) by dsimp only [S]; simp only [boxSum, Finset.sum_product, g, φ],
    ← Finset.sum_image fun x _ y _ h ↦ hinj h]
  exact hg.sum_le_tsum (S.image φ) fun q _ ↦ by dsimp only [g]; split_ifs <;> positivity

private lemma re_inner_adjointSwapDissipator_add_half_le {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) {M : ℕ} (hM : 1 ≤ M)
    (σ : HermitianHS F) :
    (⟪σ.toHilbertSchmidtOp,
        ((adjointSwapDissipator ket (toComplexCore ket (tentCutoffCore ket M σ)) +
          (1 / 2 : ℂ) • toComplexCore ket (tentCutoffCore ket M σ) :
          finiteRankComplexCore ket) : ComplexHSOp F)⟫_ℂ).re ≤
      2 * ∑' q : (ℕ × SpinSign) × (ℕ × SpinSign),
        if M < max q.1.1 q.2.1 then ‖matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 else 0 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hstar_ac : bosonPolyStar (bpAnnihil * bpCreate) = bpAnnihil * bpCreate := by
    rw [bosonPolyStar_mul, bosonPolyStar_bpCreate, bosonPolyStar_bpAnnihil]
  have hswap : ⟪σ.toHilbertSchmidtOp,
      (sandwichBosonPoly ket bpCreate bpAnnihil
        (toComplexCore ket (tentCutoffCore ket M σ)) : ComplexHSOp F)⟫_ℂ =
      ∑ n ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
        ∑ s : SpinSign, ∑ s' : SpinSign,
          ((tentWeight M n * tentWeight M n' * Real.sqrt (n + 1 : ℝ) *
              Real.sqrt (n' + 1 : ℝ) : ℝ) : ℂ) *
            (matrixEntry ket σ n s n' s' *
              starRingEnd ℂ (matrixEntry ket σ (n + 1) s (n' + 1) s')) := by
    rw [inner_sandwichBosonPoly_tentCutoffCore, bosonPolyStar_bpAnnihil]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
        rw [evalBosonPoly_bpCreate, createOp_basisKetMem, createOp_basisKetMem,
          Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, coe_basisKetMem,
          coe_basisKetMem, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← matrixEntry_eq_inner, matrixEntry_symm ket σ (n + 1) s (n' + 1) s']; push_cast; ring
  rw [adjointSwapDissipator_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    inner_add_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, hhalf]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  rw [hswap, re_inner_sandwich_diag_left_tentCutoffCore ket
      (evalBosonPoly_bpAnnihil_mul_bpCreate ket) M σ,
    re_inner_sandwich_diag_right_tentCutoffCore ket hstar_ac
      (evalBosonPoly_bpAnnihil_mul_bpCreate ket) M σ,
    re_inner_tentCutoffCore_self ket M σ, Complex.re_sum]
  simp_rw [Complex.re_sum, Complex.re_ofReal_mul]
  let f1 (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    (n + n' + 2 : ℝ) / 4 * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2
  let f2 (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    (n + n' + 2 : ℝ) / 4 * tentWeight M n * tentWeight M n' *
      ‖matrixEntry ket σ (n + 1) s (n' + 1) s'‖ ^ 2
  let fp (k k' : ℕ) (s s' : SpinSign) : ℝ :=
    (k + k' + 2 : ℝ) / 4 * tentWeight M (k + 1) * tentWeight M (k' + 1) *
      ‖matrixEntry ket σ (k + 1) s (k' + 1) s'‖ ^ 2
  let fn (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    (n + n' : ℝ) / 4 * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2
  let dL (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    (n + 1 : ℝ) * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2
  let dR (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    (n' + 1 : ℝ) * tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2
  let d0 (n n' : ℕ) (s s' : SpinSign) : ℝ :=
    tentWeight M n * tentWeight M n' * ‖matrixEntry ket σ n s n' s'‖ ^ 2
  have hmain : (∑ n ∈ Finset.range (2 * M), ∑ n' ∈ Finset.range (2 * M),
      ∑ s : SpinSign, ∑ s' : SpinSign,
        tentWeight M n * tentWeight M n' * Real.sqrt (n + 1 : ℝ) * Real.sqrt (n' + 1 : ℝ) *
          (matrixEntry ket σ n s n' s' *
            starRingEnd ℂ (matrixEntry ket σ (n + 1) s (n' + 1) s')).re) ≤
      boxSum M f1 + boxSum M f2 := by
    rw [boxSum_add]
    exact Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun n' _ ↦
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ by
        simpa [f1, f2, mul_assoc] using tent_amgm_bound (tentWeight M n * tentWeight M n')
          (mul_nonneg (tentWeight_nonneg _ _) (tentWeight_nonneg _ _)) n n'
          (matrixEntry ket σ n s n' s') (matrixEntry ket σ (n + 1) s (n' + 1) s')
  have hdiag : boxSum M f1 - 1 / 2 * boxSum M dL - 1 / 2 * boxSum M dR + 1 / 2 * boxSum M d0 =
      -boxSum M fn := by
    simp only [boxSum_mul, boxSum_sub, boxSum_add, boxSum_neg]
    exact boxSum_congr fun n _ n' _ s s' ↦ by dsimp only [f1, fn, dL, dR, d0]; ring
  have hfp_eq : boxSum M fp = ∑ k ∈ Finset.range (2 * M - 1), ∑ k' ∈ Finset.range (2 * M - 1),
      ∑ s : SpinSign, ∑ s' : SpinSign, fn (k + 1) (k' + 1) s s' := by
    let g (k k' : ℕ) (s s' : SpinSign) : ℝ :=
      (k + k' + 2 : ℝ) / 4 * ‖matrixEntry ket σ (k + 1) s (k' + 1) s'‖ ^ 2
    rw [boxSum_congr (g := fun k k' s s' ↦
          tentWeight M (k + 1) * tentWeight M (k' + 1) * g k k' s s')
        (fun k _ k' _ s s' ↦ by dsimp only [fp, g]; ring),
      boxSum_tent_succ_eq_pred hM g]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
        dsimp only [fn, g]; push_cast; ring
  calc _ ≤ boxSum M f2 - boxSum M fn := by linarith [hmain, hdiag]
    _ ≤ boxSum M f2 - boxSum M fp := sub_le_sub_left
          (hfp_eq.le.trans (sum_range_pred_succ_le_boxSum hM (f := fn) fun _ _ _ _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (tentWeight_nonneg _ _))
              (tentWeight_nonneg _ _)) (sq_nonneg _))) _
    _ ≤ boxSum M (fun k k' s s' ↦ 2 * if M < max (k + 1) (k' + 1) then
          ‖matrixEntry ket σ (k + 1) s (k' + 1) s'‖ ^ 2 else 0) := by
        rw [boxSum_sub]
        refine boxSum_le fun k hk k' hk' s s' ↦ ?_
        rw [show f2 k k' s s' - fp k k' s s' = (k + k' + 2 : ℝ) / 4 *
            (tentWeight M k * tentWeight M k' - tentWeight M (k + 1) * tentWeight M (k' + 1)) *
            ‖matrixEntry ket σ (k + 1) s (k' + 1) s'‖ ^ 2 by dsimp only [f2, fp]; ring]
        exact (mul_le_mul_of_nonneg_right (tentWeight_prod_sub_succ_le hM
          (Finset.mem_range.mp hk) (Finset.mem_range.mp hk')) (sq_nonneg _)).trans_eq
          (by split_ifs <;> ring)
    _ ≤ _ := by
        rw [← boxSum_mul]
        exact mul_le_mul_of_nonneg_left (sum_shift_if_le_tsum ket M σ) (by positivity)

/-- Upper-limit bound for the symmetric dissipator pairing `⟪σ, D_sym ρ_{N+1}⟫_ℝ`: the pairing
is bounded above by an explicit high-mode tail tending to `0` as `N → ∞`. -/
theorem tendsto_inner_symmetricDissipator_tentCutoffCore_upper {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (hD2 : IsSymmetricDissipator ket (symmetricDissipator ket)) (σ : HermitianHS F) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, ⟪σ, dissipatorOnCore ket (symmetricDissipator ket) hD2
        (tentCutoffCore ket (N + 1) σ)⟫_ℝ ≤ err N := by
  let err : ℕ → ℝ := fun N ↦ 2 * ∑' q : (ℕ × SpinSign) × (ℕ × SpinSign),
    if N + 1 < max q.1.1 q.2.1 then ‖matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 else 0
  refine ⟨err, ?_, fun N ↦ ?_⟩
  · have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
      (summable_matrixEntry_norm_sq ket σ)
      (f := fun N q ↦ if N + 1 < max q.1.1 q.2.1 then
        ‖matrixEntry ket σ q.1.1 q.1.2 q.2.1 q.2.2‖ ^ 2 else 0)
      (g := fun _ ↦ (0 : ℝ))
      (fun q ↦ tendsto_atTop_of_eventually_const (i₀ := max q.1.1 q.2.1) fun N hN ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
      (Eventually.of_forall fun N q ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
        · rw [norm_zero]; exact sq_nonneg _)
    simpa [err] using hdom.const_mul 2
  · have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
    let T := toComplexCore ket (tentCutoffCore ket (N + 1) σ)
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have h1 := re_inner_basicDissipator_sub_smul_tentCutoffCore_nonpos ket hN1 le_rfl σ
    rw [← hhalf] at h1
    have h2 := re_inner_adjointSwapDissipator_add_half_le ket hN1 σ
    rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore]
    change (⟪σ.toHilbertSchmidtOp, (symmetricDissipator ket T : ComplexHSOp F)⟫_ℂ).re ≤ err N
    rw [show symmetricDissipator ket T = (basicDissipator ket T - (1 / 2 : ℂ) • T) +
        (adjointSwapDissipator ket T + (1 / 2 : ℂ) • T) by rw [symmetricDissipator_apply]; abel,
      Submodule.coe_add, inner_add_right, Complex.add_re]
    exact add_le_of_nonpos_of_le h1 h2

end DissipatorBounds

section MainAdjointNonpositivity

private lemma adjoint_inner_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H →ₗ.[ℝ] H} (h : A = B) (σ : A.adjoint.domain) :
    ⟪(σ : H), A.adjoint σ⟫_ℝ =
      ⟪((⟨(σ : H), h ▸ σ.2⟩ : B.adjoint.domain) : H), B.adjoint ⟨(σ : H), h ▸ σ.2⟩⟫_ℝ := by
  subst h; rfl

/-- Master tent-cutoff theorem: for any physical Jaynes–Cummings pumping operator `Ae`, `0 ≤ γ`,
and symmetric dissipator `D` admitting an asymptotically nonpositive tent-cutoff upper bound,
`jcGeneratorPMap.adjoint` is dissipative on its entire Hilbert-space adjoint domain. -/
theorem inner_jcGeneratorPMap_adjoint_nonpos_of_tentCutoff {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
    (hAe : IsPhysicalJCPumping ket Ae) (hD2 : IsSymmetricDissipator ket D) (hγ : 0 ≤ γ)
    (hD_upper : ∀ σ : HermitianHS F, ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, ⟪σ, dissipatorOnCore ket D hD2 (tentCutoffCore ket (N + 1) σ)⟫_ℝ ≤ err N)
    (σ : (jcGeneratorPMap ket ωc ωa p γ Ae D
      hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint.domain) :
    ⟪(σ : HermitianHS F),
      (jcGeneratorPMap ket ωc ωa p γ Ae D
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint σ⟫_ℝ ≤ 0 := by
  let A := jcGeneratorPMap ket ωc ωa p γ Ae D hAe.isPolynomialPumping hAe.isSymmetricPumping hD2
  let σ_val : HermitianHS F := (σ : HermitianHS F)
  let η : HermitianHS F := (A.adjoint σ : HermitianHS F)
  have hd : Dense (A.domain : Set (HermitianHS F)) :=
    dense_jcGeneratorPMap_domain ket ωc ωa p γ Ae D
      hAe.isPolynomialPumping hAe.isSymmetricPumping hD2
  obtain ⟨errD, herrD_lim, herrD⟩ := hD_upper σ_val
  let lhs : ℕ → ℝ := fun N ↦ ⟪η, (tentCutoffCore ket (N + 1) σ_val : HermitianHS F)⟫_ℝ
  let rhs : ℕ → ℝ := fun N ↦
    ⟪σ_val, liouvillianOnCore ket ωc ωa p Ae
      hAe.isPolynomialPumping hAe.isSymmetricPumping (tentCutoffCore ket (N + 1) σ_val)⟫_ℝ +
      γ * errD N
  have hle (N : ℕ) : lhs N ≤ rhs N := by
    let ρN := tentCutoffCore ket (N + 1) σ_val
    have hmem : (ρN : HermitianHS F) ∈ A.domain := by rw [jcGeneratorPMap_domain]; exact ρN.2
    have hadj := LinearPMap.adjoint_isFormalAdjoint hd σ ⟨(ρN : HermitianHS F), hmem⟩
    have hAρ : (A ⟨(ρN : HermitianHS F), hmem⟩ : HermitianHS F) =
        liouvillianOnCore ket ωc ωa p Ae hAe.isPolynomialPumping hAe.isSymmetricPumping ρN +
          γ • dissipatorOnCore ket D hD2 ρN := by
      change (jcGeneratorPMap ket ωc ωa p γ Ae D
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2 ρN : HermitianHS F) = _
      rw [jcGeneratorPMap_apply]
    change lhs N = _ at hadj
    rw [hadj, hAρ, inner_add_right, inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left (herrD N) hγ]
  have hrhs : Filter.Tendsto rhs Filter.atTop (nhds 0) := by
    simpa [add_zero, mul_zero] using
      (tendsto_inner_liouvillianOnCore_tentCutoffCore ket ωc ωa p Ae hAe σ_val).add
        (herrD_lim.const_mul γ)
  rw [real_inner_comm]
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner (tendsto_tentCutoffCore ket σ_val))
    hrhs hle

/-- Unconditional full-domain adjoint dissipativity for the conservative case `D = 0` (any `γ`). -/
theorem inner_jcGeneratorPMap_adjoint_zero_nonpos {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe : IsPhysicalJCPumping ket Ae) (hD2 : IsSymmetricDissipator ket 0)
    (σ : (jcGeneratorPMap ket ωc ωa p γ Ae 0
      hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint.domain) :
    ⟪(σ : HermitianHS F),
      (jcGeneratorPMap ket ωc ωa p γ Ae 0
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint σ⟫_ℝ ≤ 0 := by
  have hD0 : dissipatorOnCore ket 0 hD2 = 0 := LinearMap.ext fun ρ ↦ HermitianHS.ext (by simp)
  have hAeq : jcGeneratorPMap ket ωc ωa p γ Ae 0
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2 =
      jcGeneratorPMap ket ωc ωa p 0 Ae 0
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2 := by
    refine LinearPMap.ext (by simp) fun x hx₁ _ ↦ ?_
    let ρ : finiteRankCore ket := ⟨x, hx₁⟩
    change (jcGeneratorPMap ket ωc ωa p γ Ae 0
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2 ρ : HermitianHS F) =
      (jcGeneratorPMap ket ωc ωa p 0 Ae 0
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2 ρ : HermitianHS F)
    simp [jcGeneratorPMap_apply, hD0]
  rw [adjoint_inner_congr hAeq σ]
  exact inner_jcGeneratorPMap_adjoint_nonpos_of_tentCutoff ket ωc ωa p 0 Ae 0 hAe hD2 le_rfl
    (fun ρ ↦ ⟨fun _ ↦ 0, tendsto_const_nhds, fun N ↦ by simp [hD0]⟩) _

/-- Unconditional full-domain adjoint dissipativity for the shifted basic dissipator `D₁ - c I`
whenever `1 / 2 ≤ c` and `0 ≤ γ`. -/
theorem inner_jcGeneratorPMap_adjoint_shiftedBasicDissipator_nonpos {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ c : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) (hAe : IsPhysicalJCPumping ket Ae)
    (hD2 : IsSymmetricDissipator ket (shiftedBasicDissipator ket c))
    (hc : 1 / 2 ≤ c) (hγ : 0 ≤ γ)
    (σ : (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
      hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint.domain) :
    ⟪(σ : HermitianHS F),
      (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint σ⟫_ℝ ≤ 0 :=
  inner_jcGeneratorPMap_adjoint_nonpos_of_tentCutoff ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
    hAe hD2 hγ
    (fun ρ ↦ ⟨fun _ ↦ 0, tendsto_const_nhds,
      fun N ↦ inner_shiftedBasicDissipator_tentCutoffCore_nonpos ket hD2 hc (Nat.succ_pos N) ρ⟩)
    σ

/-- Unconditional full-domain adjoint dissipativity for the symmetric dissipator
`D_sym = D₁ + D_{a†}` whenever `0 ≤ γ`. -/
theorem inner_jcGeneratorPMap_adjoint_symmetricDissipator_nonpos {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) (hAe : IsPhysicalJCPumping ket Ae)
    (hD2 : IsSymmetricDissipator ket (symmetricDissipator ket)) (hγ : 0 ≤ γ)
    (σ : (jcGeneratorPMap ket ωc ωa p γ Ae (symmetricDissipator ket)
      hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint.domain) :
    ⟪(σ : HermitianHS F),
      (jcGeneratorPMap ket ωc ωa p γ Ae (symmetricDissipator ket)
        hAe.isPolynomialPumping hAe.isSymmetricPumping hD2).adjoint σ⟫_ℝ ≤ 0 :=
  inner_jcGeneratorPMap_adjoint_nonpos_of_tentCutoff ket ωc ωa p γ Ae (symmetricDissipator ket)
    hAe hD2 hγ (tendsto_inner_symmetricDissipator_tentCutoffCore_upper ket hD2) σ

end MainAdjointNonpositivity

end

end Papers.arxiv_2603_17553
