module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margherita Bertè, Thierry Njougouo, Paolo
   Sarti, Tommaso Gili, "Conditional preservation of chimera states under equitable network
   coarse-graining", arXiv:2609.28733 (v1), https://arxiv.org/abs/2609.28733v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2609_28733.EquitableQuotient
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Equitable Partitions of Nonlocal Rings and Circulant Fourier Spectra

This module formalizes the modular equitable partition construction on `2p`-regular nonlocal rings,
its circulant quotient adjacency matrix, exact Fourier mode subsampling, and the spectrally
degenerate cases from `arXiv:2609.28733v1` (Supplemental Material I.a and I.c):

1. **Modular partition (`modularProj`)**: When `N_q ∣ N`, grouping `ZMod N` by residue modulo `N_q`
   via `ZMod.castHom hdiv (ZMod N_q)` yields a surjective partition with uniform cluster size
   `N / N_q`.
2. **Modular quotient adjacency & equitability (`modularQuotientAdj`)**: Counting coupling offsets
   `r ∈ {-p, ..., -1, 1, ..., p}` with `r ≡ β - α (mod N_q)` defines a symmetric circulant
   quotient matrix `A^π` satisfying `Matrix.IsEquitablePartition` and `quotientAdj π A = A^π`.
3. **Circulant Fourier eigenvalues & spectral subsampling**: Complex Fourier modes on `ZMod N`
   and `ZMod N_q` are eigenvectors of `ringAdj N p` and `modularQuotientAdj N p N_q hdiv` with real
   cosine eigenvalues `ringFourierEig N p ℓ` and `modularFourierEig p N_q η`. When `N = c * N_q`,
   lifting mode `η` produces full-ring mode `c * η` with identical eigenvalue.
4. **Degenerate modular spectra for `N = 500, p = 62`**: When `N_q = 2 * p + 1`, `A^π = J_{2p+1} -
   I_{2p+1}`; for `N = 500, p = 62`, both `N_q = 125` (`J_{125} - I_{125}`) and `N_q = 25`
   (`5 J_{25} - I_{25}`) have characteristic polynomial `(X - 124) * (X + 1)^(N_q - 1)`.
5. **Fig. 1(b) diamond quotient**: For `N = 12, p = 2, N_q = 4`, `modularQuotientAdj` gives the
   4-cluster circulant diamond graph with weights `0`, `1`, `2`, `1`.

## Main declarations

- `Papers.arxiv_2609_28733.modularProj`: Modular partition map `ZMod N → ZMod N_q`.
- `Papers.arxiv_2609_28733.cellCard_modularProj`: Uniform cluster cardinality `N / N_q`.
- `Papers.arxiv_2609_28733.modularQuotientCount`: Offset multiplicity modulo `N_q`.
- `Papers.arxiv_2609_28733.modularQuotientAdj`: Circulant modular quotient adjacency matrix.
- `Papers.arxiv_2609_28733.isEquitablePartition_modularProj`: Equitability of `modularProj`.
- `Papers.arxiv_2609_28733.modularQuotientAdj_eq_circulant`: Circulant representation of `A^π`.
- `Papers.arxiv_2609_28733.ringFourierEig`, `Papers.arxiv_2609_28733.modularFourierEig`:
  Cosine Fourier eigenvalues of the full ring and modular quotient.
- `Papers.arxiv_2609_28733.modularFourierEig_eq_ringFourierEig`: Spectral subsampling `ℓ = c η`.
- `Papers.arxiv_2609_28733.modularQuotientAdj_two_mul_add_one`: `A^π = J_{2p+1} - I_{2p+1}`.
- `Papers.arxiv_2609_28733.charpoly_of_ite_eq`: Characteristic polynomial of `a I + b (J - I)`.
- `Papers.arxiv_2609_28733.modularQuotientAdj_500_62_125_charpoly`,
  `Papers.arxiv_2609_28733.modularQuotientAdj_500_62_25_charpoly`: Degenerate spectra for
  `N = 500, p = 62`.
- `Papers.arxiv_2609_28733.modularQuotientAdj_12_2_4`: Fig. 1(b) quotient matrix.

## Source correspondence

- `Arxiv_main_with_supplement.tex`, lines 183–193 and Fig. 1(b)
  (`Tikz/equitable_partitions_ring_color_blind_friendly.tex`, lines 114–137).
- `Arxiv_main_with_supplement.tex`, spectral resolution discussion (lines 289–290).
- `Arxiv_main_with_supplement.tex`, Supplemental Material `app:spectral-details`, Section I.a
  (lines 322–354) and Section I.c (line 411).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28733

open scoped BigOperators Matrix Polynomial

section ModularPartition

/-- Modular partition map `π : ZMod N → ZMod N_q` grouping nodes according to their residue
modulo `N_q` (`SM I.a`, lines 324–328). -/
def modularProj (N N_q : ℕ) (hdiv : N_q ∣ N) : ZMod N → ZMod N_q :=
  ZMod.castHom hdiv (ZMod N_q)

theorem modularProj_def (N N_q : ℕ) (hdiv : N_q ∣ N) :
    modularProj N N_q hdiv = ZMod.castHom hdiv (ZMod N_q) := by
  unfold modularProj
  rfl

@[simp]
theorem modularProj_apply (N N_q : ℕ) (hdiv : N_q ∣ N) (i : ZMod N) :
    modularProj N N_q hdiv i = ZMod.castHom hdiv (ZMod N_q) i := by
  unfold modularProj
  rfl

/-- The modular partition map `modularProj N N_q hdiv` is surjective. -/
theorem modularProj_surjective (N N_q : ℕ) (hdiv : N_q ∣ N) :
    Function.Surjective (modularProj N N_q hdiv) :=
  ZMod.castHom_surjective hdiv

theorem modularProj_add (N N_q : ℕ) (hdiv : N_q ∣ N) (i j : ZMod N) :
    modularProj N N_q hdiv (i + j) = modularProj N N_q hdiv i + modularProj N N_q hdiv j :=
  map_add (ZMod.castHom hdiv (ZMod N_q)) i j

theorem modularProj_sub (N N_q : ℕ) (hdiv : N_q ∣ N) (i j : ZMod N) :
    modularProj N N_q hdiv (i - j) = modularProj N N_q hdiv i - modularProj N N_q hdiv j :=
  map_sub (ZMod.castHom hdiv (ZMod N_q)) i j

theorem modularProj_neg (N N_q : ℕ) (hdiv : N_q ∣ N) (i : ZMod N) :
    modularProj N N_q hdiv (-i) = -modularProj N N_q hdiv i :=
  map_neg (ZMod.castHom hdiv (ZMod N_q)) i

theorem modularProj_natCast (N N_q : ℕ) (hdiv : N_q ∣ N) (k : ℕ) :
    modularProj N N_q hdiv (k : ZMod N) = (k : ZMod N_q) :=
  map_natCast (ZMod.castHom hdiv (ZMod N_q)) k

theorem modularProj_intCast (N N_q : ℕ) (hdiv : N_q ∣ N) (z : ℤ) :
    modularProj N N_q hdiv (z : ZMod N) = (z : ZMod N_q) :=
  map_intCast (ZMod.castHom hdiv (ZMod N_q)) z

private lemma cellCard_modularProj_eq (N N_q : ℕ) [NeZero N] (hdiv : N_q ∣ N)
    (α β : ZMod N_q) :
    cellCard (modularProj N N_q hdiv) α = cellCard (modularProj N N_q hdiv) β := by
  obtain ⟨i₀, hi₀⟩ := modularProj_surjective N N_q hdiv (β - α)
  rw [cellCard_def, cellCard_def]
  refine Finset.card_bij (fun i _ ↦ i + i₀) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, modularProj_add, hi₀] at hi ⊢
    rw [hi]
    abel
  · intro i₁ _ i₂ _ h
    exact add_right_cancel h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j - i₀, ?_, sub_add_cancel j i₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, modularProj_sub, hj, hi₀]
    abel

/-- Every cell `C_α` of the modular partition has cardinality `c = N / N_q` (`SM I.a`, line 329).
-/
theorem cellCard_modularProj (N N_q : ℕ) [NeZero N] [NeZero N_q] (hdiv : N_q ∣ N)
    (α : ZMod N_q) :
    cellCard (modularProj N N_q hdiv) α = N / N_q := by
  have hpart : (Finset.univ : Finset (ZMod N)).card =
      ∑ β : ZMod N_q, (Finset.univ.filter fun i : ZMod N ↦ modularProj N N_q hdiv i = β).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hsum : (∑ β : ZMod N_q,
      (Finset.univ.filter fun i : ZMod N ↦ modularProj N N_q hdiv i = β).card) =
      N_q * cellCard (modularProj N N_q hdiv) α := by
    have hcongr : ∀ β ∈ (Finset.univ : Finset (ZMod N_q)),
        (Finset.univ.filter fun i : ZMod N ↦ modularProj N N_q hdiv i = β).card =
          cellCard (modularProj N N_q hdiv) α := by
      intro β _
      rw [← cellCard_def, cellCard_modularProj_eq N N_q hdiv β α]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [Finset.card_univ, ZMod.card, hsum] at hpart
  have hpos : 0 < N_q := NeZero.pos N_q
  calc
    cellCard (modularProj N N_q hdiv) α =
        (N_q * cellCard (modularProj N N_q hdiv) α) / N_q :=
      (Nat.mul_div_cancel_left _ hpos).symm
    _ = N / N_q := by rw [← hpart]

end ModularPartition

section ModularQuotientAdj

/-- Number of ring coupling offsets `r ∈ ringOffsets N p` whose residue modulo `N_q` equals `d`
(`SM I.a`, Eq. on lines 333–340). -/
def modularQuotientCount (N p N_q : ℕ) (hdiv : N_q ∣ N) (d : ZMod N_q) : ℕ :=
  ((ringOffsets N p).filter fun r ↦ modularProj N N_q hdiv r = d).card

theorem modularQuotientCount_def (N p N_q : ℕ) (hdiv : N_q ∣ N) (d : ZMod N_q) :
    modularQuotientCount N p N_q hdiv d =
      ((ringOffsets N p).filter fun r ↦ modularProj N N_q hdiv r = d).card := by
  unfold modularQuotientCount
  rfl

/-- When `2 * p < N`, `modularQuotientCount` counts integers `r ∈ {-p, ..., -1, 1, ..., p}` with
`r ≡ d (mod N_q)` (`SM I.a`, line 333). -/
theorem modularQuotientCount_eq_card_Icc {N p N_q : ℕ}
    (hdiv : N_q ∣ N) (hp : 2 * p < N) (d : ZMod N_q) :
    modularQuotientCount N p N_q hdiv d =
      (((Finset.Icc (-(p : ℤ)) (p : ℤ)) \ {0}).filter fun z : ℤ ↦ (z : ZMod N_q) = d).card := by
  rw [modularQuotientCount_def, ringOffsets_def, Finset.filter_image, Finset.card_image_of_injOn]
  · refine congrArg Finset.card (Finset.filter_congr fun z _ ↦ ?_)
    simp only [modularProj_intCast]
  · exact (injOn_intCast_Icc_of_two_mul_lt hp).mono fun z hz ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1

/-- Symmetric invariance of `modularQuotientCount` under negation `d ↦ -d`. -/
theorem modularQuotientCount_neg (N p N_q : ℕ) (hdiv : N_q ∣ N) (d : ZMod N_q) :
    modularQuotientCount N p N_q hdiv (-d) = modularQuotientCount N p N_q hdiv d := by
  rw [modularQuotientCount_def, modularQuotientCount_def]
  refine Finset.card_bij (fun r _ ↦ -r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨(neg_mem_ringOffsets_iff r).mpr hr.1, by rw [modularProj_neg, hr.2, neg_neg]⟩
  · intro r₁ _ r₂ _ h
    exact neg_injective h
  · intro r hr
    simp only [Finset.mem_filter] at hr
    refine ⟨-r, ?_, neg_neg r⟩
    simp only [Finset.mem_filter]
    exact ⟨(neg_mem_ringOffsets_iff r).mpr hr.1, by rw [modularProj_neg, hr.2]⟩

/-- Quotient adjacency matrix `A^π` of the modular partition on `ZMod N_q`, with entries
`A^π_{αβ} = |{r ∈ R : r ≡ β - α (mod N_q)}|` (`SM I.a`, lines 333–342). -/
def modularQuotientAdj (N p N_q : ℕ) (hdiv : N_q ∣ N) :
    Matrix (ZMod N_q) (ZMod N_q) ℝ :=
  Matrix.of fun α β ↦ (modularQuotientCount N p N_q hdiv (β - α) : ℝ)

theorem modularQuotientAdj_def (N p N_q : ℕ) (hdiv : N_q ∣ N) :
    modularQuotientAdj N p N_q hdiv =
      Matrix.of fun α β ↦ (modularQuotientCount N p N_q hdiv (β - α) : ℝ) := by
  unfold modularQuotientAdj
  rfl

@[simp]
theorem modularQuotientAdj_apply (N p N_q : ℕ) (hdiv : N_q ∣ N) (α β : ZMod N_q) :
    modularQuotientAdj N p N_q hdiv α β =
      (modularQuotientCount N p N_q hdiv (β - α) : ℝ) := by
  unfold modularQuotientAdj
  rfl

/-- The modular partition `modularProj N N_q hdiv` is an equitable partition of `ringAdj N p`
with quotient matrix `modularQuotientAdj N p N_q hdiv` (`SM I.a`, lines 331–342). -/
theorem isEquitablePartition_modularProj (N p N_q : ℕ) [NeZero N] (hdiv : N_q ∣ N) :
    Matrix.IsEquitablePartition (modularProj N N_q hdiv) (modularQuotientAdj N p N_q hdiv)
      (ringAdj N p) := by
  intro i β
  simp only [ringAdj_apply, Finset.sum_boole, Finset.filter_filter, modularQuotientAdj_apply,
    modularQuotientCount_def, Nat.cast_inj]
  refine Finset.card_bij (fun j _ ↦ j - i) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, by rw [modularProj_sub, hj.1]⟩
  · intro j₁ _ j₂ _ h
    exact sub_left_inj.mp h
  · intro r hr
    simp only [Finset.mem_filter] at hr
    refine ⟨i + r, ?_, add_sub_cancel_left i r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left, modularProj_add,
      hr.2]
    exact ⟨by abel, hr.1⟩

/-- The canonical quotient adjacency matrix `quotientAdj` of `modularProj` equals
`modularQuotientAdj`. -/
theorem quotientAdj_modularProj (N p N_q : ℕ) [NeZero N] [NeZero N_q] (hdiv : N_q ∣ N) :
    quotientAdj (modularProj N N_q hdiv) (ringAdj N p) = modularQuotientAdj N p N_q hdiv :=
  quotientAdj_eq_of_isEquitablePartition (modularProj_surjective N N_q hdiv)
    (isEquitablePartition_modularProj N p N_q hdiv)

/-- The modular quotient adjacency matrix is circulant (`SM I.a`, line 342). -/
theorem modularQuotientAdj_eq_circulant (N p N_q : ℕ) (hdiv : N_q ∣ N) :
    modularQuotientAdj N p N_q hdiv =
      Matrix.circulant (fun d : ZMod N_q ↦ (modularQuotientCount N p N_q hdiv (-d) : ℝ)) := by
  ext α β
  simp only [modularQuotientAdj_apply, Matrix.circulant_apply, neg_sub]

/-- The modular quotient adjacency matrix is symmetric. -/
theorem modularQuotientAdj_isSymm (N p N_q : ℕ) (hdiv : N_q ∣ N) :
    (modularQuotientAdj N p N_q hdiv).IsSymm := by
  rw [modularQuotientAdj_eq_circulant, Matrix.circulant_isSymm_iff]
  intro d
  rw [neg_neg, modularQuotientCount_neg]

end ModularQuotientAdj

section CirculantFourier

/-- Full-ring cosine Fourier eigenvalue `λ_ℓ^{(N)} = 2 ∑_{r=1}^p cos(2π ℓ r / N)` (`SM I.a`,
line 344). -/
noncomputable def ringFourierEig (N p ℓ : ℕ) : ℝ :=
  2 * ∑ r ∈ Finset.Icc 1 p, Real.cos (2 * Real.pi * (ℓ : ℝ) * (r : ℝ) / (N : ℝ))

theorem ringFourierEig_def (N p ℓ : ℕ) :
    ringFourierEig N p ℓ =
      2 * ∑ r ∈ Finset.Icc 1 p, Real.cos (2 * Real.pi * (ℓ : ℝ) * (r : ℝ) / (N : ℝ)) := by
  unfold ringFourierEig
  rfl

/-- Modular-quotient cosine Fourier eigenvalue `μ_η^{(N_q)} = 2 ∑_{r=1}^p cos(2π η r / N_q)`
(`SM I.a`, line 344). -/
noncomputable def modularFourierEig (p N_q η : ℕ) : ℝ :=
  2 * ∑ r ∈ Finset.Icc 1 p, Real.cos (2 * Real.pi * (η : ℝ) * (r : ℝ) / (N_q : ℝ))

theorem modularFourierEig_def (p N_q η : ℕ) :
    modularFourierEig p N_q η =
      2 * ∑ r ∈ Finset.Icc 1 p, Real.cos (2 * Real.pi * (η : ℝ) * (r : ℝ) / (N_q : ℝ)) := by
  unfold modularFourierEig
  rfl

/-- Complex Fourier mode `v_ℓ(j) = exp(2π i ℓ j / N)` on `ZMod N`. -/
noncomputable def ringFourierMode (N ℓ : ℕ) (j : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (ZMod.val j : ℂ) / (N : ℂ))

theorem ringFourierMode_def (N ℓ : ℕ) (j : ZMod N) :
    ringFourierMode N ℓ j =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (ZMod.val j : ℂ) / (N : ℂ)) := by
  unfold ringFourierMode
  rfl

/-- Complex Fourier mode `u_η(α) = exp(2π i η α / N_q)` on `ZMod N_q`. -/
noncomputable def modularFourierMode (N_q η : ℕ) (α : ZMod N_q) : ℂ :=
  ringFourierMode N_q η α

theorem modularFourierMode_def (N_q η : ℕ) (α : ZMod N_q) :
    modularFourierMode N_q η α =
      Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (ZMod.val α : ℂ) / (N_q : ℂ)) := by
  unfold modularFourierMode ringFourierMode
  rfl

private lemma ringFourierMode_intCast (N ℓ : ℕ) [NeZero N] (z : ℤ) :
    ringFourierMode N ℓ (z : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (z : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdvd : (N : ℤ) ∣ (ZMod.val (z : ZMod N) : ℤ) - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := hdvd
  have hval : (ZMod.val (z : ZMod N) : ℂ) = (z : ℂ) + (N : ℂ) * (k : ℂ) := by
    have hk' : ((ZMod.val (z : ZMod N) : ℤ) : ℂ) = ((z + (N : ℤ) * k : ℤ) : ℂ) := by
      congr 1
      omega
    simpa using hk'
  rw [ringFourierMode_def, hval]
  have hsplit :
      2 * Real.pi * Complex.I * (ℓ : ℂ) * ((z : ℂ) + (N : ℂ) * (k : ℂ)) / (N : ℂ) =
        2 * Real.pi * Complex.I * (ℓ : ℂ) * (z : ℂ) / (N : ℂ) +
          ((ℓ : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hN]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_add_exp_neg_of_real (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp ((-(θ : ℂ)) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  have hneg : (-(θ : ℂ)) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by simp
  rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Every Fourier mode `ringFourierMode N ℓ` is an eigenvector of `(ringAdj N p).map Complex.ofReal`
with eigenvalue `(ringFourierEig N p ℓ : ℂ)` (`SM I.a`, line 344). -/
theorem ringAdj_mulVec_ringFourierMode {N p ℓ : ℕ} [NeZero N] (hp : 2 * p < N) :
    (ringAdj N p).map Complex.ofReal *ᵥ ringFourierMode N ℓ =
      (ringFourierEig N p ℓ : ℂ) • ringFourierMode N ℓ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ringAdj_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Pi.smul_apply, smul_eq_mul]
  have hsum_filter :
      (∑ j : ZMod N, (if j - i ∈ ringOffsets N p then (1 : ℂ) else 0) * ringFourierMode N ℓ j) =
        ∑ r ∈ ringOffsets N p, ringFourierMode N ℓ (i + r) := by
    have hite :
        (∑ j : ZMod N, (if j - i ∈ ringOffsets N p then (1 : ℂ) else 0) * ringFourierMode N ℓ j) =
          ∑ j : ZMod N, if j - i ∈ ringOffsets N p then ringFourierMode N ℓ j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j - i) ?_ ?_ ?_ ?_
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact sub_left_inj.mp h
    · intro r hr
      refine ⟨i + r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left i r⟩
      simpa [add_sub_cancel_left] using hr
    · intro j _
      rw [add_sub_cancel]
  rw [hsum_filter, ringOffsets_def, Finset.sum_image
    ((injOn_intCast_Icc_of_two_mul_lt hp).mono fun z hz ↦ (Finset.mem_sdiff.mp hz).1)]
  have hterm : ∀ z : ℤ,
      ringFourierMode N ℓ (i + (z : ZMod N)) =
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (z : ℂ) / (N : ℂ)) *
          ringFourierMode N ℓ i := by
    intro z
    have hi : i + (z : ZMod N) = (((ZMod.val i : ℤ) + z : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hi, ringFourierMode_intCast, ringFourierMode_def, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  have hsplit : (Finset.Icc (-(p : ℤ)) (p : ℤ)) \ {0} =
      (Finset.Icc 1 p).image (fun r : ℕ ↦ (r : ℤ)) ∪
        (Finset.Icc 1 p).image (fun r : ℕ ↦ -(r : ℤ)) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hz0⟩
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · right
        refine ⟨(-z).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · exact False.elim (hz0 rfl)
      · left
        refine ⟨z.toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro (⟨r, ⟨hr1, hr2⟩, rfl⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩) <;>
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Finset.Icc 1 p).image (fun r : ℕ ↦ (r : ℤ)))
      ((Finset.Icc 1 p).image (fun r : ℕ ↦ -(r : ℤ))) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r₂, hr₂, h2'⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_Icc] at hr₁ hr₂
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective (neg_injective h)),
    ← Finset.sum_add_distrib, ringFourierEig_def, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum (Finset.Icc 1 p)
      (fun r ↦ Real.cos (2 * Real.pi * (ℓ : ℝ) * (r : ℝ) / (N : ℝ))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast
  set θ : ℝ := 2 * Real.pi * (ℓ : ℝ) * (r : ℝ) / (N : ℝ)
  have hpos :
      2 * Real.pi * Complex.I * (ℓ : ℂ) * (r : ℂ) / (N : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have hneg :
      2 * Real.pi * Complex.I * (ℓ : ℂ) * (-(r : ℂ)) / (N : ℂ) = (-(θ : ℂ)) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [hpos, hneg, exp_add_exp_neg_of_real]
  simp [θ]

/-- Exact spectral subsampling identity (`SM I.a`, line 344): when `N = c * N_q` (`N ≠ 0`,
`N_q ≠ 0`), the quotient cosine eigenvalue `μ_η^{(N_q)}` equals the full-ring eigenvalue
`λ_{c η}^{(N)}`. -/
theorem modularFourierEig_eq_ringFourierEig {N p N_q c η : ℕ} [NeZero N]
    (hN : N = c * N_q) (hNq : N_q ≠ 0) :
    modularFourierEig p N_q η = ringFourierEig N p (c * η) := by
  have hc : (c : ℝ) ≠ 0 := by
    intro hc0
    have : c = 0 := Nat.cast_eq_zero.mp hc0
    subst this
    rw [zero_mul] at hN
    exact NeZero.ne N hN
  have hNq' : (N_q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNq
  rw [modularFourierEig_def, ringFourierEig_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [hN]
  push_cast
  field_simp [hc, hNq']

/-- Lifting quotient Fourier mode `u_η` via the partition indicator matrix `P` produces the
full-ring Fourier mode `v_{c η}` (`SM I.a`, line 344). -/
theorem indicatorMatrix_mulVec_modularFourierMode {N N_q c η : ℕ} [NeZero N] [NeZero N_q]
    (hN : N = c * N_q) (hdiv : N_q ∣ N) :
    indicatorMatrix (modularProj N N_q hdiv) ℂ *ᵥ modularFourierMode N_q η =
      ringFourierMode N (c * η) := by
  have hc : (c : ℂ) ≠ 0 := by
    intro hc0
    have : c = 0 := Nat.cast_eq_zero.mp hc0
    subst this
    rw [zero_mul] at hN
    exact NeZero.ne N hN
  have hNq : (N_q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_q)
  have hN' : (N : ℂ) = (c : ℂ) * (N_q : ℂ) := by exact_mod_cast hN
  ext j
  rw [indicatorMatrix_mulVec, Function.comp_apply, modularProj_apply]
  have hj : j = ((ZMod.val j : ℤ) : ZMod N) := by simp
  rw [hj, map_intCast]
  change ringFourierMode N_q η ((ZMod.val j : ℤ) : ZMod N_q) =
    ringFourierMode N (c * η) ((ZMod.val j : ℤ) : ZMod N)
  rw [ringFourierMode_intCast, ringFourierMode_intCast]
  congr 1
  rw [hN']
  push_cast
  field_simp [hc, hNq]

/-- Every quotient Fourier mode `modularFourierMode N_q η` is an eigenvector of
`(modularQuotientAdj N p N_q hdiv).map Complex.ofReal` with eigenvalue
`(modularFourierEig p N_q η : ℂ)` (`SM I.a`, line 344). -/
theorem modularQuotientAdj_mulVec_modularFourierMode {N p N_q η : ℕ} [NeZero N] [NeZero N_q]
    (hdiv : N_q ∣ N) (hp : 2 * p < N) :
    (modularQuotientAdj N p N_q hdiv).map Complex.ofReal *ᵥ modularFourierMode N_q η =
      (modularFourierEig p N_q η : ℂ) • modularFourierMode N_q η := by
  set c : ℕ := N / N_q
  have hN : N = c * N_q := (Nat.div_mul_cancel hdiv).symm
  let π := modularProj N N_q hdiv
  have hsurj : Function.Surjective π := modularProj_surjective N N_q hdiv
  have hinterR : ringAdj N p * indicatorMatrix π ℝ =
      indicatorMatrix π ℝ * modularQuotientAdj N p N_q hdiv := by
    rw [← quotientAdj_modularProj N p N_q hdiv]
    exact mul_indicatorMatrix_quotientAdj hsurj (isEquitablePartition_modularProj N p N_q hdiv)
  have hinterC : (ringAdj N p).map Complex.ofReal * indicatorMatrix π ℂ =
      indicatorMatrix π ℂ * (modularQuotientAdj N p N_q hdiv).map Complex.ofReal := by
    ext i α
    have hentry := congr_fun (congr_fun hinterR i) α
    simp only [Matrix.mul_apply, Matrix.map_apply, indicatorMatrix_apply] at hentry ⊢
    have hcast := congrArg Complex.ofReal hentry
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using hcast
  have hlift : indicatorMatrix π ℂ *ᵥ
      ((modularQuotientAdj N p N_q hdiv).map Complex.ofReal *ᵥ modularFourierMode N_q η) =
      indicatorMatrix π ℂ *ᵥ ((modularFourierEig p N_q η : ℂ) • modularFourierMode N_q η) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hinterC, ← Matrix.mulVec_mulVec,
      indicatorMatrix_mulVec_modularFourierMode hN hdiv, ringAdj_mulVec_ringFourierMode hp,
      modularFourierEig_eq_ringFourierEig hN (NeZero.ne N_q)]
  have hdiff : indicatorMatrix π ℂ *ᵥ
      ((modularQuotientAdj N p N_q hdiv).map Complex.ofReal *ᵥ modularFourierMode N_q η -
        (modularFourierEig p N_q η : ℂ) • modularFourierMode N_q η) = 0 := by
    rw [Matrix.mulVec_sub, hlift, sub_self]
  by_contra hne
  exact indicatorMatrix_mulVec_ne_zero hsurj (sub_ne_zero.mpr hne) hdiff

end CirculantFourier

section DegenerateModularSpectra

/-- When `N_q = 2 * p + 1` divides `N`, the modular quotient adjacency matrix equals
`J_{2p+1} - I_{2p+1}` (`SM I.a`, line 349). -/
theorem modularQuotientAdj_two_mul_add_one (N p : ℕ) [NeZero N] (hdiv : 2 * p + 1 ∣ N) :
    modularQuotientAdj N p (2 * p + 1) hdiv =
      Matrix.of (fun α β : ZMod (2 * p + 1) ↦ if α = β then (0 : ℝ) else 1) := by
  have hp : 2 * p < N := by
    have hle := Nat.le_of_dvd (NeZero.pos N) hdiv
    omega
  ext α β
  rw [modularQuotientAdj_apply, Matrix.of_apply,
    modularQuotientCount_eq_card_Icc hdiv hp (β - α)]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [sub_self, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hz
    intro hz0
    have h0 : ((0 : ℤ) : ZMod (2 * p + 1)) = 0 := by simp
    have heq : z = 0 :=
      injOn_intCast_Icc_of_two_mul_lt (Nat.lt_succ_self (2 * p))
        (by simp [hz.1.1, hz.1.2]) (by simp) (hz0.trans h0.symm)
    exact hz.2 heq
  · have hd : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
    simp only [hαβ, ↓reduceIte, Nat.cast_eq_one, Finset.card_eq_one]
    have hval_pos : 0 < ZMod.val (β - α) :=
      Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero _).mp h0)
    have hval_lt : ZMod.val (β - α) < 2 * p + 1 := ZMod.val_lt (β - α)
    let z₀ : ℤ := if ZMod.val (β - α) ≤ p then (ZMod.val (β - α) : ℤ)
      else (ZMod.val (β - α) : ℤ) - (2 * p + 1 : ℤ)
    have hz₀_mem : z₀ ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)) \ {0} := by
      simp only [z₀, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
      split_ifs <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hz₀_cast : (z₀ : ZMod (2 * p + 1)) = β - α := by
      simp only [z₀]
      split_ifs
      · simp
      · push_cast
        have hchar : ((2 * p + 1 : ℕ) : ZMod (2 * p + 1)) = 0 := ZMod.natCast_self (2 * p + 1)
        push_cast at hchar
        rw [ZMod.natCast_zmod_val, hchar, sub_zero]
    refine ⟨z₀, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hzc⟩
      exact injOn_intCast_Icc_of_two_mul_lt (Nat.lt_succ_self (2 * p))
        (by simp [hz1]) (by simpa using (Finset.mem_sdiff.mp hz₀_mem).1)
        (hzc.trans hz₀_cast.symm)
    · rintro rfl
      have hmem := Finset.mem_sdiff.mp hz₀_mem
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hmem
      exact ⟨hmem, hz₀_cast⟩

/-- For `N = 500, p = 62, N_q = 125`, the modular quotient adjacency matrix is `J_{125} - I_{125}`
(`SM I.a`, line 349). -/
theorem modularQuotientAdj_500_62_125 :
    modularQuotientAdj 500 62 125 (by decide) =
      Matrix.of (fun α β : ZMod 125 ↦ if α = β then (0 : ℝ) else 1) :=
  modularQuotientAdj_two_mul_add_one 500 62 (by decide)

/-- For `N = 500, p = 62, N_q = 25`, the modular quotient adjacency matrix is `5 J_{25} - I_{25}`
(`SM I.a`, line 350). -/
theorem modularQuotientAdj_500_62_25 :
    modularQuotientAdj 500 62 25 (by decide) =
      Matrix.of (fun α β : ZMod 25 ↦ if α = β then (4 : ℝ) else 5) := by
  have hcount : ∀ d : ZMod 25,
      (((Finset.Icc (-62 : ℤ) 62) \ {0}).filter fun z : ℤ ↦ (z : ZMod 25) = d).card =
        if d = 0 then 4 else 5 := by
    intro d
    let a : ℤ := if ZMod.val d ≤ 12 then (ZMod.val d : ℤ) else (ZMod.val d : ℤ) - 25
    have ha_lt : ZMod.val d < 25 := ZMod.val_lt d
    have ha_bounds : -12 ≤ a ∧ a ≤ 12 := by
      simp only [a]
      split_ifs <;> omega
    have ha_cast : (a : ZMod 25) = d := by
      simp only [a]
      split_ifs
      · simp
      · push_cast
        have hchar : ((25 : ℕ) : ZMod 25) = 0 := ZMod.natCast_self 25
        push_cast at hchar
        rw [ZMod.natCast_zmod_val, hchar, sub_zero]
    let S : Finset ℤ := (Finset.Icc (-62 : ℤ) 62).filter fun z : ℤ ↦ (z : ZMod 25) = d
    have hS_eq : S = (Finset.Icc (-2 : ℤ) 2).image (fun q : ℤ ↦ 25 * q + a) := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hz1, hz2⟩, hzc⟩
        have hdvd : ((25 : ℕ) : ℤ) ∣ z - a := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hzc, ha_cast, sub_self]
        norm_num at hdvd
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        push_cast
        have hchar : ((25 : ℕ) : ZMod 25) = 0 := ZMod.natCast_self 25
        push_cast at hchar
        rw [hchar, zero_mul, zero_add, ha_cast]
    have hS_card : S.card = 5 := by
      rw [hS_eq, Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ by omega), Int.card_Icc]
      omega
    have hfilter_sdiff :
        (((Finset.Icc (-62 : ℤ) 62) \ {0}).filter fun z : ℤ ↦ (z : ZMod 25) = d) = S \ {0} := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
      tauto
    rw [hfilter_sdiff]
    by_cases hd0 : d = 0
    · subst hd0
      have h0S : (0 : ℤ) ∈ S := by
        simp [S]
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0S),
        Finset.card_singleton, hS_card]
      simp
    · have h0S : (0 : ℤ) ∉ S := by
        simp [S, Ne.symm hd0]
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0S, hS_card]
      simp [hd0]
  ext α β
  rw [modularQuotientAdj_apply, Matrix.of_apply,
    modularQuotientCount_eq_card_Icc (by decide) (by decide) (β - α)]
  norm_num only [Nat.cast_ofNat]
  rw [hcount]
  by_cases hαβ : α = β
  · subst hαβ
    simp
  · have hd : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
    simp [hαβ, hd]

/-- The all-ones vector is an eigenvector of `a I + b (J - I)` with eigenvalue `a + (n - 1) b`. -/
theorem of_ite_eq_mulVec_ones {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℝ) :
    (Matrix.of fun α β : ι ↦ if α = β then a else b) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (a + ((Fintype.card ι - 1 : ℕ) : ℝ) * b) • (fun _ ↦ 1) := by
  ext α
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
  have hrest : ∑ β ∈ Finset.univ.erase α, (if α = β then a else b) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * b := by
    have hcongr : ∀ β ∈ Finset.univ.erase α, (if α = β then a else b) = b := by
      intro β hβ
      simp [(Finset.mem_erase.mp hβ).1.symm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, nsmul_eq_mul]
  simp [hrest]

/-- Every zero-sum vector `∑ α, u α = 0` is an eigenvector of `a I + b (J - I)` with eigenvalue
`a - b`. -/
theorem of_ite_eq_mulVec_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℝ)
    {u : ι → ℝ} (hu : ∑ α : ι, u α = 0) :
    (Matrix.of fun α β : ι ↦ if α = β then a else b) *ᵥ u = (a - b) • u := by
  ext α
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
  have hrest : ∑ β ∈ Finset.univ.erase α, (if α = β then a else b) * u β =
      b * ∑ β ∈ Finset.univ.erase α, u β := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp [(Finset.mem_erase.mp hβ).1.symm]
  have herase : ∑ β ∈ Finset.univ.erase α, u β = -u α := by
    have hsum := Finset.add_sum_erase Finset.univ u (Finset.mem_univ α)
    linarith
  simp only [↓reduceIte, hrest, herase]
  ring

/-- Characteristic polynomial `(X - (a + (n - 1) b)) * (X - (a - b))^(n - 1)` of any
`n × n` matrix (`n ≥ 1`) with diagonal `a` and off-diagonal `b`, deduced from
`Matrix.charpoly_shiftedBlockEquitableMatrix`. -/
theorem charpoly_of_ite_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a b : ℝ) :
    (Matrix.of fun α β : ι ↦ if α = β then a else b).charpoly =
      (Polynomial.X - Polynomial.C (a + ((Fintype.card ι - 1 : ℕ) : ℝ) * b)) *
        (Polynomial.X - Polynomial.C (a - b)) ^ (Fintype.card ι - 1) := by
  let e : ι ≃ Σ _ : Unit, Fin (Fintype.card ι) :=
    (Fintype.equivFin ι).trans
      { toFun := fun k ↦ ⟨(), k⟩
        invFun := fun p ↦ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨(), _⟩ ↦ rfl }
  have hreindex :
      (Matrix.of fun α β : ι ↦ if α = β then a else b).reindex e e =
        Matrix.shiftedBlockEquitableMatrix (fun _ : Unit ↦ Fintype.card ι)
          (fun _ ↦ a) (fun _ ↦ b) 0 := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.shiftedBlockEquitableMatrix_apply]
    by_cases huv : u = v
    · subst huv
      simp
    · have heuv : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
      simp [huv, heuv]
  rw [← Matrix.charpoly_reindex e, hreindex,
    Matrix.charpoly_shiftedBlockEquitableMatrix (fun _ : Unit ↦ Fintype.card ι)
      (fun _ ↦ Fintype.card_pos) (fun _ ↦ a) (fun _ ↦ b) 0,
    Fintype.prod_unique]
  congr 1
  rw [Matrix.charpoly, Matrix.det_unique]
  simp [Matrix.charmatrix, sub_eq_add_neg, add_comm]

/-- Characteristic polynomial `(X - 124) * (X + 1)^124` of `modularQuotientAdj 500 62 125`
(`SM I.a`, line 351). -/
theorem modularQuotientAdj_500_62_125_charpoly :
    (modularQuotientAdj 500 62 125 (by decide)).charpoly =
      (Polynomial.X - Polynomial.C 124) * (Polynomial.X + 1) ^ 124 := by
  rw [modularQuotientAdj_500_62_125, charpoly_of_ite_eq, ZMod.card]
  norm_num

/-- Characteristic polynomial `(X - 124) * (X + 1)^24` of `modularQuotientAdj 500 62 25`
(`SM I.a`, line 351). -/
theorem modularQuotientAdj_500_62_25_charpoly :
    (modularQuotientAdj 500 62 25 (by decide)).charpoly =
      (Polynomial.X - Polynomial.C 124) * (Polynomial.X + 1) ^ 24 := by
  rw [modularQuotientAdj_500_62_25, charpoly_of_ite_eq, ZMod.card]
  norm_num

end DegenerateModularSpectra

section DiamondExample

/-- Modular quotient adjacency matrix for the Fig. 1(b) example (`N = 12, p = 2, N_q = 4`):
zero diagonal, weight `1` along the 4-cycle (`β - α ∈ {1, 3}`), and weight `2` across opposite
diamond pairs (`β - α = 2`) (`SM I.c`, line 411; Fig. 1(b)). -/
theorem modularQuotientAdj_12_2_4 :
    modularQuotientAdj 12 2 4 (by decide) =
      Matrix.of (fun α β : ZMod 4 ↦
        if β - α = 0 then (0 : ℝ) else if β - α = 2 then 2 else 1) := by
  have hIcc : (Finset.Icc (-2 : ℤ) 2) \ {0} = {-2, -1, 1, 2} := by decide
  have hcount : ∀ d : ZMod 4,
      (((Finset.Icc (-2 : ℤ) 2) \ {0}).filter fun z : ℤ ↦ (z : ZMod 4) = d).card =
        if d = 0 then 0 else if d = 2 then 2 else 1 := by
    intro d
    rw [hIcc]
    fin_cases d <;> decide
  ext α β
  rw [modularQuotientAdj_apply, Matrix.of_apply,
    modularQuotientCount_eq_card_Icc (by decide) (by decide) (β - α)]
  norm_num only [Nat.cast_ofNat]
  rw [hcount]
  split_ifs <;> norm_num

/-- Explicit edge weights of the 4-cluster diamond quotient graph in Fig. 1(b)
(`Tikz/equitable_partitions_ring_color_blind_friendly.tex`, lines 114–137). -/
theorem modularQuotientAdj_12_2_4_entries (α : ZMod 4) :
    modularQuotientAdj 12 2 4 (by decide) α α = 0 ∧
      modularQuotientAdj 12 2 4 (by decide) α (α + 1) = 1 ∧
      modularQuotientAdj 12 2 4 (by decide) α (α + 2) = 2 ∧
      modularQuotientAdj 12 2 4 (by decide) α (α + 3) = 1 := by
  rw [modularQuotientAdj_12_2_4]
  simp only [Matrix.of_apply, sub_self, add_sub_cancel_left]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · rfl
  · split_ifs with h1
    · exact absurd h1 (by decide)
    · rfl
  · split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · rfl

end DiamondExample

end Papers.arxiv_2609_28733
