module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Two-Cut Coherence of
   Quintic Forms: Lifting Separations and Second-Derivative Completeness", arXiv:2608.07611,
   https://arxiv.org/abs/2608.07611. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Core Definitions for Two-Cut Coherence of Homogeneous Polynomials

This module defines the core complexity invariants, Zariski topology on spaces of homogeneous
polynomials, and directional-derivative operators from Karthik Sheshadri, *Two-Cut Coherence of
Quintic Forms: Lifting Separations and Second-Derivative Completeness* (`arXiv:2608.07611`, §2).

## Main definitions

* `Papers.arxiv_2608_07611.HasOneCutWidth`, `oneCutComplexity`: degree-`k` restricted strength
  `C_k(f)` (`Definition 2.1`, `def:complexities`, `main.tex:227-239`).
* `Papers.arxiv_2608_07611.HasTwoCutWidth`, `twoCutComplexity`: two-cut coherence complexity
  `C_{k,ℓ}(f)` (`Definition 2.1`, `def:complexities`, `main.tex:227-239`).
* `Papers.arxiv_2608_07611.HomogMonomial`, `homogCoords`, `IsZariskiClosed`, `zariskiClosure`,
  `IsProjZariskiClosed`: affine and projective Zariski topology on homogeneous forms `R_d`.
* `Papers.arxiv_2608_07611.HasBorderOneCutWidth`, `borderOneCutComplexity`,
  `HasBorderTwoCutWidth`, `borderTwoCutComplexity`: Zariski-border complexities `\underline{C}_k(f)`
  and `\underline{C}_{k,ℓ}(f)` (`Definition 2.1`).
* `Papers.arxiv_2608_07611.dirDeriv`, `dirDerivSq`, `secondDerivSliceMax`: constant-coefficient
  directional derivative `∂_u` and the maximal second-derivative slice rank `Δ_2(f)`
  (`eq:Delta-def`, `main.tex:278-280`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07611

open MvPolynomial

/-! ### Helper lemmas for homogeneity -/

section HomogHelpers

variable {σ F : Type*} [CommSemiring F]

private lemma degree_eq_of_mem_support {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) {m : σ →₀ ℕ} (hm : m ∈ f.support) : m.degree = d := by
  by_contra hne
  exact Finsupp.mem_support_iff.mp hm (hf.coeff_eq_zero hne)

/-- Scalar multiplication preserves `IsHomogeneous`. -/
theorem isHomogeneous_smul {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (c : F) : (c • f).IsHomogeneous d := by
  rw [← mem_homogeneousSubmodule] at hf ⊢
  exact (homogeneousSubmodule σ F d).smul_mem c hf

/-- Variable renaming preserves `IsHomogeneous`. -/
theorem isHomogeneous_rename {τ : Type*} (φ : σ → τ) {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) : (MvPolynomial.rename φ f).IsHomogeneous d := by
  rw [← homogeneousComponent_eq_self hf, rename_homogeneousComponent]
  exact homogeneousComponent_isHomogeneous d _

/-- A degree-`0` homogeneous polynomial is a constant `C (f.coeff 0)`. -/
theorem eq_C_of_isHomogeneous_zero {f : MvPolynomial σ F} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) := by
  conv_lhs => rw [← homogeneousComponent_eq_self hf, homogeneousComponent_zero]

end HomogHelpers

/-! ### Monomial splitting and restricted strength / two-cut coherence -/

section ComplexityDefs

variable {σ F : Type*} [CommSemiring F]

/-- Existence of a degree-`(k, d - k)` one-cut decomposition of `f` of width `r`. -/
def HasOneCutWidth (k d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  ∃ (p q : Fin r → MvPolynomial σ F),
    (∀ i, (p i).IsHomogeneous k) ∧
    (∀ i, (q i).IsHomogeneous (d - k)) ∧
    f = ∑ i, p i * q i

/-- Characterization of `HasOneCutWidth`. -/
theorem hasOneCutWidth_iff {k d r : ℕ} {f : MvPolynomial σ F} :
    HasOneCutWidth k d f r ↔
      ∃ (p q : Fin r → MvPolynomial σ F),
        (∀ i, (p i).IsHomogeneous k) ∧
        (∀ i, (q i).IsHomogeneous (d - k)) ∧
        f = ∑ i, p i * q i :=
  Iff.rfl

/-- The degree-`k` restricted strength `C_k(f)` (at `k = 1`, polynomial slice rank), defined as
the least width `r` of a representation `f = ∑_{i=1}^r p_i q_i` with `p_i ∈ R_k` and
`q_i ∈ R_{d - k}` (`Definition 2.1`, `def:complexities`, `main.tex:227-239`). -/
def oneCutComplexity (k d : ℕ) (f : MvPolynomial σ F) : ℕ :=
  sInf {r : ℕ | HasOneCutWidth k d f r}

/-- Existence of a degree-`(k, l - k, d - l)` two-cut representation of `f` of width `r`. -/
def HasTwoCutWidth (k l d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  ∃ (p : Fin r → MvPolynomial σ F)
    (m : Fin r → Fin r → MvPolynomial σ F)
    (q : Fin r → MvPolynomial σ F),
    (∀ i, (p i).IsHomogeneous k) ∧
    (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
    (∀ j, (q j).IsHomogeneous (d - l)) ∧
    f = ∑ i, ∑ j, p i * m i j * q j

/-- Characterization of `HasTwoCutWidth`. -/
theorem hasTwoCutWidth_iff {k l d r : ℕ} {f : MvPolynomial σ F} :
    HasTwoCutWidth k l d f r ↔
      ∃ (p : Fin r → MvPolynomial σ F)
        (m : Fin r → Fin r → MvPolynomial σ F)
        (q : Fin r → MvPolynomial σ F),
        (∀ i, (p i).IsHomogeneous k) ∧
        (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
        (∀ j, (q j).IsHomogeneous (d - l)) ∧
        f = ∑ i, ∑ j, p i * m i j * q j :=
  Iff.rfl

/-- The two-cut coherence complexity `C_{k,ℓ}(f)`, defined as the least `r` for which
`f = ∑_{i,j=1}^r p_i m_{ij} q_j` with `p_i ∈ R_k`, `m_{ij} ∈ R_{ℓ - k}`, and `q_j ∈ R_{d - ℓ}`
(`Definition 2.1`, `def:complexities`, `main.tex:227-239`). -/
def twoCutComplexity (k l d : ℕ) (f : MvPolynomial σ F) : ℕ :=
  sInf {r : ℕ | HasTwoCutWidth k l d f r}

private lemma exists_finsupp_add_degree {m : σ →₀ ℕ} {k d : ℕ}
    (hm : m.degree = d) (hk : k ≤ d) :
    ∃ m₁ m₂ : σ →₀ ℕ, m₁ + m₂ = m ∧ m₁.degree = k ∧ m₂.degree = d - k := by
  classical
  induction k generalizing m d with
  | zero =>
    exact ⟨0, m, zero_add m, by simp, by simpa using hm⟩
  | succ k ih =>
    have hd : 0 < m.degree := by omega
    have hne : m.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [Finsupp.degree_apply, h, Finset.sum_empty] at hd
      omega
    obtain ⟨x, hx⟩ := hne
    have hmx : 1 ≤ m x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    set m' := m - Finsupp.single x 1
    have hadd : m' + Finsupp.single x 1 = m := by
      ext y
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hxy
      · subst hxy; omega
      · simp
    have hdeg' : m'.degree = d - 1 := by
      have h1 : (m' + Finsupp.single x 1).degree = m'.degree + (Finsupp.single x 1).degree :=
        map_add Finsupp.degree m' (Finsupp.single x 1)
      rw [hadd, hm, Finsupp.degree_single] at h1
      omega
    obtain ⟨m₁, m₂, h12, hd1, hd2⟩ := ih hdeg' (by omega)
    refine ⟨m₁ + Finsupp.single x 1, m₂, ?_, ?_, ?_⟩
    · calc
        m₁ + Finsupp.single x 1 + m₂ = (m₁ + m₂) + Finsupp.single x 1 := by abel
        _ = m' + Finsupp.single x 1 := by rw [h12]
        _ = m := hadd
    · rw [map_add, hd1, Finsupp.degree_single]
    · omega

/-- Every homogeneous polynomial of degree `d` admits a one-cut decomposition at any cut
`k ≤ d`. -/
theorem exists_hasOneCutWidth {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    ∃ r, HasOneCutWidth k d f r := by
  classical
  let e := f.support.equivFin
  have hsplit : ∀ m ∈ f.support,
      ∃ m₁ m₂ : σ →₀ ℕ, m₁ + m₂ = m ∧ m₁.degree = k ∧ m₂.degree = d - k :=
    fun m hm ↦ exists_finsupp_add_degree (degree_eq_of_mem_support hf hm) hk
  let p : Fin f.support.card → MvPolynomial σ F := fun i ↦
    monomial (hsplit (e.symm i).1 (e.symm i).2).choose (f.coeff (e.symm i).1)
  let q : Fin f.support.card → MvPolynomial σ F := fun i ↦
    monomial (hsplit (e.symm i).1 (e.symm i).2).choose_spec.choose 1
  refine ⟨f.support.card, p, q, ?_, ?_, ?_⟩
  · intro i
    exact isHomogeneous_monomial (f.coeff (e.symm i).1)
      (hsplit (e.symm i).1 (e.symm i).2).choose_spec.choose_spec.2.1
  · intro i
    exact isHomogeneous_monomial (1 : F)
      (hsplit (e.symm i).1 (e.symm i).2).choose_spec.choose_spec.2.2
  · calc
      f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
      _ = ∑ m : f.support, monomial m.1 (f.coeff m.1) := (Finset.sum_attach _ _).symm
      _ = ∑ i : Fin f.support.card, monomial (e.symm i).1 (f.coeff (e.symm i).1) :=
        (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin f.support.card, p i * q i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [p, q, monomial_mul_monomial, mul_one]
        rw [(hsplit (e.symm i).1 (e.symm i).2).choose_spec.choose_spec.1]

/-- Every homogeneous polynomial of degree `d` admits a two-cut representation at cuts
`k ≤ l ≤ d`. -/
theorem exists_hasTwoCutWidth {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    ∃ r, HasTwoCutWidth k l d f r := by
  classical
  obtain ⟨r, p, q', hp, hq', rfl⟩ := exists_hasOneCutWidth hf (hkl.trans hld)
  have hex : ∀ i : Fin r, ∃ s, HasOneCutWidth (l - k) (d - k) (q' i) s := fun i ↦
    exists_hasOneCutWidth (hq' i) (by omega)
  let s : Fin r → ℕ := fun i ↦ (hex i).choose
  let a : ∀ i : Fin r, Fin (s i) → MvPolynomial σ F := fun i ↦ (hex i).choose_spec.choose
  let b : ∀ i : Fin r, Fin (s i) → MvPolynomial σ F :=
    fun i ↦ (hex i).choose_spec.choose_spec.choose
  have ha : ∀ i j, (a i j).IsHomogeneous (l - k) :=
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.1
  have hb : ∀ i j, (b i j).IsHomogeneous (d - l) := fun i j ↦ by
    have hdeg : d - k - (l - k) = d - l := by omega
    rw [← hdeg]
    exact (hex i).choose_spec.choose_spec.choose_spec.2.1 j
  have hq'_eq : ∀ i, q' i = ∑ j : Fin (s i), a i j * b i j :=
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec.2.2
  let R := ∑ i : Fin r, s i
  let e : (Σ i : Fin r, Fin (s i)) ≃ Fin R := Fintype.equivFinOfCardEq (by simp [R])
  let P : Fin R → MvPolynomial σ F := fun t ↦ p (e.symm t).1
  let M : Fin R → Fin R → MvPolynomial σ F := fun t₁ t₂ ↦
    if t₁ = t₂ then a (e.symm t₁).1 (e.symm t₁).2 else 0
  let Q : Fin R → MvPolynomial σ F := fun t ↦ b (e.symm t).1 (e.symm t).2
  refine ⟨R, P, M, Q, ?_, ?_, ?_, ?_⟩
  · intro t; exact hp _
  · intro t₁ t₂
    simp only [M]
    split_ifs
    · exact ha _ _
    · exact isHomogeneous_zero _ _ _
  · intro t; exact hb _ _
  · calc
      ∑ i : Fin r, p i * q' i
        = ∑ i : Fin r, ∑ j : Fin (s i), p i * a i j * b i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hq'_eq i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ x : (Σ i : Fin r, Fin (s i)), p x.1 * a x.1 x.2 * b x.1 x.2 :=
          (Fintype.sum_sigma (fun x : (Σ i : Fin r, Fin (s i)) ↦
            p x.1 * a x.1 x.2 * b x.1 x.2)).symm
      _ = ∑ t : Fin R, P t * M t t * Q t := by
          refine (Fintype.sum_equiv e.symm _ _ fun t ↦ ?_).symm
          simp [P, M, Q]
      _ = ∑ t₁ : Fin R, ∑ t₂ : Fin R, P t₁ * M t₁ t₂ * Q t₂ := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.sum_eq_single t₁]
          · intro t₂ _ hne
            simp [M, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ t₁) h

/-- Monotonicity of `HasOneCutWidth` in the width parameter `r`. -/
theorem HasOneCutWidth.mono {k d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r₁) (hle : r₁ ≤ r₂) :
    HasOneCutWidth k d f r₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  refine ⟨Fin.append p (fun _ ↦ 0), Fin.append q (fun _ ↦ 0), ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hp a
    · simpa using isHomogeneous_zero σ F k
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hq a
    · simpa using isHomogeneous_zero σ F (d - k)
  · rw [Fin.sum_univ_add]
    simp

/-- Monotonicity of `HasTwoCutWidth` in the width parameter `r`. -/
theorem HasTwoCutWidth.mono {k l d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r₁) (hle : r₁ ≤ r₂) :
    HasTwoCutWidth k l d f r₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨p, m, q, hp, hm, hq, rfl⟩ := h
  let p' : Fin (r₁ + c) → MvPolynomial σ F := Fin.append p (fun _ ↦ 0)
  let q' : Fin (r₁ + c) → MvPolynomial σ F := Fin.append q (fun _ ↦ 0)
  let m' : Fin (r₁ + c) → Fin (r₁ + c) → MvPolynomial σ F := fun i j ↦
    Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ m a b) (fun _ ↦ 0) j) (fun _ ↦ 0) i
  refine ⟨p', m', q', ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [p'] using hp a
    · simpa [p'] using isHomogeneous_zero σ F k
  · intro i j
    refine Fin.addCases (fun a ↦ ?_) (fun _ ↦ ?_) i
    · refine Fin.addCases (fun b ↦ ?_) (fun _ ↦ ?_) j
      · simpa [m'] using hm a b
      · simpa [m'] using isHomogeneous_zero σ F (l - k)
    · simpa [m'] using isHomogeneous_zero σ F (l - k)
  · intro j
    refine Fin.addCases (fun b ↦ ?_) (fun _ ↦ ?_) j
    · simpa [q'] using hq b
    · simpa [q'] using isHomogeneous_zero σ F (d - l)
  · rw [Fin.sum_univ_add]
    have hzero : ∑ i : Fin c, ∑ j : Fin (r₁ + c),
        p' (Fin.natAdd r₁ i) * m' (Fin.natAdd r₁ i) j * q' j = 0 := by
      simp [p', m']
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_add]
    simp [p', m', q']

/-- `HasOneCutWidth k d f r` implies `oneCutComplexity k d f ≤ r`. -/
theorem oneCutComplexity_le {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) : oneCutComplexity k d f ≤ r :=
  Nat.sInf_le h

/-- A homogeneous polynomial attains its `oneCutComplexity`. -/
theorem hasOneCutWidth_oneCutComplexity {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    HasOneCutWidth k d f (oneCutComplexity k d f) := by
  have hne : {r : ℕ | HasOneCutWidth k d f r}.Nonempty := exists_hasOneCutWidth hf hk
  exact Nat.sInf_mem hne

/-- Characterization of `oneCutComplexity k d f ≤ r` for homogeneous `f`. -/
theorem oneCutComplexity_le_iff {k d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d f ≤ r ↔ HasOneCutWidth k d f r :=
  ⟨fun h ↦ (hasOneCutWidth_oneCutComplexity hf hk).mono h, oneCutComplexity_le⟩

/-- `HasTwoCutWidth k l d f r` implies `twoCutComplexity k l d f ≤ r`. -/
theorem twoCutComplexity_le {k l d r : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r) : twoCutComplexity k l d f ≤ r :=
  Nat.sInf_le h

/-- A homogeneous polynomial attains its `twoCutComplexity`. -/
theorem hasTwoCutWidth_twoCutComplexity {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    HasTwoCutWidth k l d f (twoCutComplexity k l d f) := by
  have hne : {r : ℕ | HasTwoCutWidth k l d f r}.Nonempty := exists_hasTwoCutWidth hf hkl hld
  exact Nat.sInf_mem hne

/-- Characterization of `twoCutComplexity k l d f ≤ r` for homogeneous `f`. -/
theorem twoCutComplexity_le_iff {k l d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f ≤ r ↔ HasTwoCutWidth k l d f r :=
  ⟨fun h ↦ (hasTwoCutWidth_twoCutComplexity hf hkl hld).mono h, twoCutComplexity_le⟩

/-- The zero polynomial has one-cut complexity `0`. -/
@[simp]
theorem oneCutComplexity_zero (k d : ℕ) :
    oneCutComplexity k d (0 : MvPolynomial σ F) = 0 :=
  Nat.eq_zero_of_le_zero <| oneCutComplexity_le
    ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- The zero polynomial has two-cut complexity `0`. -/
@[simp]
theorem twoCutComplexity_zero (k l d : ℕ) :
    twoCutComplexity k l d (0 : MvPolynomial σ F) = 0 :=
  Nat.eq_zero_of_le_zero <| twoCutComplexity_le
    ⟨Fin.elim0, fun i ↦ i.elim0, Fin.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- A polynomial of one-cut width `0` is zero. -/
theorem eq_zero_of_hasOneCutWidth_zero {k d : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f 0) : f = 0 := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  simp

/-- A nonzero homogeneous polynomial has positive one-cut complexity. -/
theorem oneCutComplexity_pos {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) (hne : f ≠ 0) :
    0 < oneCutComplexity k d f := by
  by_contra h
  have h0 : oneCutComplexity k d f = 0 := by omega
  have hw := hasOneCutWidth_oneCutComplexity hf hk
  rw [h0] at hw
  exact hne (eq_zero_of_hasOneCutWidth_zero hw)

/-- Subadditivity of `HasOneCutWidth`. -/
theorem HasOneCutWidth.add {k d r₁ r₂ : ℕ} {f g : MvPolynomial σ F}
    (hf : HasOneCutWidth k d f r₁) (hg : HasOneCutWidth k d g r₂) :
    HasOneCutWidth k d (f + g) (r₁ + r₂) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, hp₂, hq₂, rfl⟩ := hg
  refine ⟨Fin.append p₁ p₂, Fin.append q₁ q₂, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hp₁ a
    · simpa using hp₂ b
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hq₁ a
    · simpa using hq₂ b
  · rw [Fin.sum_univ_add]
    simp

/-- Subadditivity of `oneCutComplexity`. -/
theorem oneCutComplexity_add_le {k d : ℕ} {f g : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d (f + g) ≤ oneCutComplexity k d f + oneCutComplexity k d g :=
  oneCutComplexity_le <|
    (hasOneCutWidth_oneCutComplexity hf hk).add (hasOneCutWidth_oneCutComplexity hg hk)

/-- Finite-sum subadditivity of `oneCutComplexity`. -/
theorem oneCutComplexity_sum_le {ι : Type*} {k d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ F) (hf : ∀ i ∈ s, (f i).IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, oneCutComplexity k d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : (f a).IsHomogeneous d := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).IsHomogeneous d := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (∑ i ∈ s, f i).IsHomogeneous d := IsHomogeneous.sum s f d hfs
    exact (oneCutComplexity_add_le hfa hsum hk).trans (Nat.add_le_add_left (ih hfs) _)

/-- Scalar multiplication preserves `HasOneCutWidth`. -/
theorem HasOneCutWidth.smul {k d r : ℕ} {f : MvPolynomial σ F} (c : F)
    (h : HasOneCutWidth k d f r) : HasOneCutWidth k d (c • f) r := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  refine ⟨fun i ↦ c • p i, q, fun i ↦ isHomogeneous_smul (hp i) c, hq, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc]

/-- Scalar multiplication preserves `HasTwoCutWidth`. -/
theorem HasTwoCutWidth.smul {k l d r : ℕ} {f : MvPolynomial σ F} (c : F)
    (h : HasTwoCutWidth k l d f r) : HasTwoCutWidth k l d (c • f) r := by
  obtain ⟨p, m, q, hp, hm, hq, rfl⟩ := h
  refine ⟨fun i ↦ c • p i, m, q, fun i ↦ isHomogeneous_smul (hp i) c, hm, hq, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc]

/-- Symmetry of one-cut width: `HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r` when
`k ≤ d`. -/
theorem hasOneCutWidth_symm {k d r : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r := by
  constructor <;> rintro ⟨p, q, hp, hq, rfl⟩
  · refine ⟨q, p, hq, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
    rw [Nat.sub_sub_self hk]
    exact hp i
  · refine ⟨q, p, fun i ↦ ?_, hp, Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
    rw [Nat.sub_sub_self hk] at hq
    exact hq i

/-- Symmetry of one-cut complexity: `C_k(f) = C_{d - k}(f)` when `k ≤ d`. -/
theorem oneCutComplexity_symm {k d : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    oneCutComplexity k d f = oneCutComplexity (d - k) d f := by
  simp only [oneCutComplexity]
  congr 1
  ext r
  exact hasOneCutWidth_symm hk

/-- For any finite variable set `σ`, every degree-`d` form (`1 ≤ d`) has slice rank at most
`Fintype.card σ`. -/
theorem hasOneCutWidth_one_card [Fintype σ] {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    HasOneCutWidth 1 d f (Fintype.card σ) := by
  classical
  by_cases hne : IsEmpty σ
  · have hf0 : f = 0 := by
      have h0 : f.IsHomogeneous 0 := isHomogeneous_of_isEmpty σ F f
      by_contra hfn
      have := hf.inj_right h0 hfn
      omega
    subst hf0
    have hcard : Fintype.card σ = 0 := Fintype.card_eq_zero
    rw [hcard]
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  · rw [not_isEmpty_iff] at hne
    have hpick : ∀ m ∈ f.support, ∃ i : σ, 1 ≤ m i := by
      intro m hm
      have hdeg : m.degree = d := degree_eq_of_mem_support hf hm
      have hne_m : m.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [Finsupp.degree_apply, h, Finset.sum_empty] at hdeg
        omega
      obtain ⟨i, hi⟩ := hne_m
      exact ⟨i, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)⟩
    let pick : (σ →₀ ℕ) → σ := fun m ↦
      if hm : m ∈ f.support then (hpick m hm).choose else Classical.arbitrary σ
    let e := Fintype.equivFin σ
    let p : Fin (Fintype.card σ) → MvPolynomial σ F := fun idx ↦ X (e.symm idx)
    let q : Fin (Fintype.card σ) → MvPolynomial σ F := fun idx ↦
      ∑ m ∈ f.support.filter (fun m ↦ pick m = e.symm idx),
        monomial (m - Finsupp.single (e.symm idx) 1) (f.coeff m)
    refine ⟨p, q, ?_, ?_, ?_⟩
    · intro idx; exact isHomogeneous_X F (e.symm idx)
    · intro idx
      refine IsHomogeneous.sum _ _ (d - 1) fun m hm ↦ ?_
      obtain ⟨hmf, hpm⟩ := Finset.mem_filter.mp hm
      have h1 : 1 ≤ m (e.symm idx) := by
        rw [← hpm]
        simp only [pick, hmf, ↓reduceDIte]
        exact (hpick m hmf).choose_spec
      have hadd : (m - Finsupp.single (e.symm idx) 1) + Finsupp.single (e.symm idx) 1 = m := by
        ext y
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hy
        · subst hy; omega
        · simp
      have hdeg : (m - Finsupp.single (e.symm idx) 1).degree = d - 1 := by
        have htot : ((m - Finsupp.single (e.symm idx) 1) + Finsupp.single (e.symm idx) 1).degree =
            (m - Finsupp.single (e.symm idx) 1).degree + (Finsupp.single (e.symm idx) 1).degree :=
          map_add Finsupp.degree _ _
        rw [hadd, degree_eq_of_mem_support hf hmf, Finsupp.degree_single] at htot
        omega
      exact isHomogeneous_monomial (f.coeff m) hdeg
    · calc
        f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
        _ = ∑ i : σ, ∑ m ∈ f.support.filter (fun m ↦ pick m = i), monomial m (f.coeff m) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (fun _ _ ↦ Finset.mem_univ _)]
        _ = ∑ idx : Fin (Fintype.card σ),
              ∑ m ∈ f.support.filter (fun m ↦ pick m = e.symm idx), monomial m (f.coeff m) :=
            (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
        _ = ∑ idx : Fin (Fintype.card σ), p idx * q idx := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp only [p, q, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            obtain ⟨hmf, hpm⟩ := Finset.mem_filter.mp hm
            have h1 : 1 ≤ m (e.symm idx) := by
              rw [← hpm]
              simp only [pick, hmf, ↓reduceDIte]
              exact (hpick m hmf).choose_spec
            have hadd :
                Finsupp.single (e.symm idx) 1 + (m - Finsupp.single (e.symm idx) 1) = m := by
              ext y
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hy
              · subst hy; omega
              · simp
            rw [X, monomial_mul_monomial, one_mul, hadd]

/-- Slice rank of any degree-`d` form (`1 ≤ d`) in finitely many variables is at most
`Fintype.card σ`. -/
theorem oneCutComplexity_one_le_card [Fintype σ] {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    oneCutComplexity 1 d f ≤ Fintype.card σ :=
  oneCutComplexity_le (hasOneCutWidth_one_card hf hd)

/-- Renaming variables along a map `φ : σ → τ` does not increase one-cut width. -/
theorem HasOneCutWidth.rename {τ : Type*} (φ : σ → τ) {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) :
    HasOneCutWidth k d (MvPolynomial.rename φ f) r := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  refine ⟨fun i ↦ MvPolynomial.rename φ (p i), fun i ↦ MvPolynomial.rename φ (q i),
    fun i ↦ isHomogeneous_rename φ (hp i), fun i ↦ isHomogeneous_rename φ (hq i), ?_⟩
  simp [map_sum, map_mul]

/-- Renaming variables along a map `φ : σ → τ` does not increase two-cut width. -/
theorem HasTwoCutWidth.rename {τ : Type*} (φ : σ → τ) {k l d r : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r) :
    HasTwoCutWidth k l d (MvPolynomial.rename φ f) r := by
  obtain ⟨p, m, q, hp, hm, hq, rfl⟩ := h
  refine ⟨fun i ↦ MvPolynomial.rename φ (p i), fun i j ↦ MvPolynomial.rename φ (m i j),
    fun j ↦ MvPolynomial.rename φ (q j),
    fun i ↦ isHomogeneous_rename φ (hp i), fun i j ↦ isHomogeneous_rename φ (hm i j),
    fun j ↦ isHomogeneous_rename φ (hq j), ?_⟩
  simp [map_sum, map_mul]

/-- Equivalence of variable sets preserves `oneCutComplexity`. -/
theorem oneCutComplexity_rename_equiv {τ : Type*} (e : σ ≃ τ) {k d : ℕ}
    (f : MvPolynomial σ F) :
    oneCutComplexity k d (MvPolynomial.rename e f) = oneCutComplexity k d f := by
  simp only [oneCutComplexity]
  congr 1
  ext r
  constructor
  · intro h
    simpa [rename_rename] using h.rename e.symm
  · exact HasOneCutWidth.rename e

/-- Evaluating variables with a homogeneous linear map (`aeval` of linear forms) preserves
`HasOneCutWidth`. -/
theorem HasOneCutWidth.aeval_linear {τ : Type*} (L : σ → MvPolynomial τ F)
    (hL : ∀ i, (L i).IsHomogeneous 1) {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) :
    HasOneCutWidth k d (aeval L f) r := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  have hhom : ∀ {m : ℕ} {g : MvPolynomial σ F},
      g.IsHomogeneous m → (aeval L g).IsHomogeneous m := by
    intro m g hg
    rw [g.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ m fun s hs ↦ ?_
    rw [aeval_monomial]
    have hdeg : s.degree = m := degree_eq_of_mem_support hg hs
    have hprod : (s.prod fun i e ↦ L i ^ e).IsHomogeneous s.degree := by
      rw [Finsupp.prod, Finsupp.degree_apply]
      refine IsHomogeneous.prod s.support (fun i ↦ L i ^ s i) (fun i ↦ s i) ?_
      intro i _
      simpa using (hL i).pow (s i)
    rw [hdeg] at hprod
    simpa [algebraMap_eq] using hprod.C_mul (g.coeff s)
  refine ⟨fun i ↦ aeval L (p i), fun i ↦ aeval L (q i),
    fun i ↦ hhom (hp i), fun i ↦ hhom (hq i), ?_⟩
  simp [map_sum, map_mul]

/-- Embedding variables via `Sum.inr : σ → τ ⊕ σ` preserves `oneCutComplexity`. -/
theorem oneCutComplexity_rename_inr {τ : Type*} {k d : ℕ} (f : MvPolynomial σ F) :
    oneCutComplexity k d (MvPolynomial.rename (Sum.inr : σ → τ ⊕ σ) f) =
      oneCutComplexity k d f := by
  simp only [oneCutComplexity]
  congr 1
  ext r
  constructor
  · intro h
    let L : τ ⊕ σ → MvPolynomial σ F := Sum.elim (fun _ ↦ 0) X
    have hL : ∀ i, (L i).IsHomogeneous 1 := by
      rintro (a | b)
      · exact isHomogeneous_zero σ F 1
      · exact isHomogeneous_X F b
    have hret : aeval L (MvPolynomial.rename Sum.inr f) = f := by
      rw [aeval_rename]
      have hcomp : L ∘ Sum.inr = X := by funext b; rfl
      rw [hcomp, aeval_X_left]
      rfl
    rw [← hret]
    exact h.aeval_linear L hL
  · exact HasOneCutWidth.rename Sum.inr

end ComplexityDefs

section ComplexityField

variable {σ F : Type*} [Field F]

/-- Scaling by a nonzero scalar preserves `oneCutComplexity`. -/
theorem oneCutComplexity_smul {k d : ℕ} {f : MvPolynomial σ F} {c : F} (hc : c ≠ 0) :
    oneCutComplexity k d (c • f) = oneCutComplexity k d f := by
  simp only [oneCutComplexity]
  congr 1
  ext r
  constructor
  · intro h
    simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹
  · exact HasOneCutWidth.smul c

/-- Negation preserves `oneCutComplexity`. -/
@[simp]
theorem oneCutComplexity_neg {k d : ℕ} (f : MvPolynomial σ F) :
    oneCutComplexity k d (-f) = oneCutComplexity k d f := by
  simpa using oneCutComplexity_smul (f := f) (c := (-1 : F)) (by simp)

/-- `oneCutComplexity` of `f - g` is bounded by the sum of the two complexities. -/
theorem oneCutComplexity_sub_le {k d : ℕ} {f g : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d (f - g) ≤ oneCutComplexity k d f + oneCutComplexity k d g := by
  rw [sub_eq_add_neg, ← oneCutComplexity_neg g]
  exact oneCutComplexity_add_le hf hg.neg hk

end ComplexityField

/-! ### Coordinate space of homogeneous forms and Zariski topology -/

section Zariski

/-- Exponent vectors of total degree `d` over `σ`. -/
abbrev HomogMonomial (σ : Type*) (d : ℕ) := { m : σ →₀ ℕ // m.degree = d }

/-- Equivalence between `HomogMonomial σ d` and tuples `σ → Fin (d + 1)` summing to `d`. -/
def homogMonomialEquivFinFun (σ : Type*) [Fintype σ] (d : ℕ) :
    HomogMonomial σ d ≃ { f : σ → Fin (d + 1) // ∑ i, (f i : ℕ) = d } where
  toFun m := ⟨fun i ↦ ⟨m.1 i, Nat.lt_succ_of_le <| by
    have hle : m.1 i ≤ ∑ j ∈ m.1.support, m.1 j := by
      by_cases hi : i ∈ m.1.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    exact hle.trans_eq (by rw [← Finsupp.degree_apply]; exact m.2)⟩, by
    have hsum : ∑ i : σ, m.1 i = m.1.degree := by
      rw [Finsupp.degree_apply]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm
    exact hsum.trans m.2⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f.1 i : ℕ)), by
    rw [Finsupp.degree_apply]
    have hsum : ∑ i ∈ (Finsupp.equivFunOnFinite.symm (fun i ↦ (f.1 i : ℕ))).support,
        (Finsupp.equivFunOnFinite.symm (fun i ↦ (f.1 i : ℕ))) i = ∑ i : σ, (f.1 i : ℕ) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      exact Finsupp.notMem_support_iff.mp hi
    exact hsum.trans f.2⟩
  left_inv m := by
    ext i
    simp
  right_inv f := by
    ext i
    simp

/-- `HomogMonomial σ d` is finite when `σ` is finite. -/
instance instFintypeHomogMonomial (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype (HomogMonomial σ d) := by
  classical
  exact Fintype.ofEquiv _ (homogMonomialEquivFinFun σ d).symm

/-- Linear equivalence identifying `MvPolynomial.homogeneousSubmodule σ F d` with its
monomial-coefficient coordinate space `HomogMonomial σ d → F`. -/
def homogCoords (σ F : Type*) [CommSemiring F] [Fintype σ] (d : ℕ) :
    MvPolynomial.homogeneousSubmodule σ F d ≃ₗ[F] (HomogMonomial σ d → F) where
  toFun f m := f.1.coeff m.1
  map_add' f g := by ext m; simp
  map_smul' c f := by ext m; simp
  invFun c := ⟨∑ m : HomogMonomial σ d, monomial m.1 (c m), by
    rw [mem_homogeneousSubmodule]
    exact IsHomogeneous.sum _ _ d fun m _ ↦ isHomogeneous_monomial (c m) m.2⟩
  left_inv f := by
    classical
    ext m
    simp only [coeff_sum, coeff_monomial]
    by_cases hm : m.degree = d
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hb
        split_ifs with heq
        · exact absurd (Subtype.ext heq) hb
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : f.1.coeff m = 0 := f.2.coeff_eq_zero hm
      rw [hzero]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with heq
      · exact absurd (heq ▸ b.2) hm
      · rfl
  right_inv c := by
    classical
    ext m
    simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      split_ifs with heq
      · exact absurd (Subtype.ext heq) hb
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem homogCoords_apply {σ F : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    (f : MvPolynomial.homogeneousSubmodule σ F d) (m : HomogMonomial σ d) :
    homogCoords σ F d f m = f.1.coeff m.1 := by
  rfl

/-- `MvPolynomial.homogeneousSubmodule σ F d` is finite-dimensional when `σ` is finite. -/
theorem finiteDimensional_homogeneousSubmodule (σ F : Type*) [Field F] [Finite σ] (d : ℕ) :
    FiniteDimensional F (MvPolynomial.homogeneousSubmodule σ F d) := by
  have := Fintype.ofFinite σ
  exact (homogCoords σ F d).symm.finiteDimensional

variable {σ F : Type*} [Field F] [Fintype σ]

/-- A subset of `R_d = MvPolynomial.homogeneousSubmodule σ F d` is Zariski closed if its
coordinate image in `HomogMonomial σ d → F` is the common zero locus of an ideal of polynomials. -/
def IsZariskiClosed (d : ℕ) (S : Set (MvPolynomial.homogeneousSubmodule σ F d)) : Prop :=
  ∃ I : Ideal (MvPolynomial (HomogMonomial σ d) F),
    homogCoords σ F d '' S = MvPolynomial.zeroLocus F I

/-- Characterization of `IsZariskiClosed`. -/
theorem isZariskiClosed_iff {d : ℕ} {S : Set (MvPolynomial.homogeneousSubmodule σ F d)} :
    IsZariskiClosed d S ↔
      ∃ I : Ideal (MvPolynomial (HomogMonomial σ d) F),
        homogCoords σ F d '' S = MvPolynomial.zeroLocus F I :=
  Iff.rfl

/-- The Zariski closure of a subset `S ⊆ R_d`: the smallest Zariski-closed subset containing `S`,
given by `zeroLocus (vanishingIdeal S)` in monomial coordinates. -/
def zariskiClosure (d : ℕ) (S : Set (MvPolynomial.homogeneousSubmodule σ F d)) :
    Set (MvPolynomial.homogeneousSubmodule σ F d) :=
  homogCoords σ F d ⁻¹'
    MvPolynomial.zeroLocus F (MvPolynomial.vanishingIdeal F (homogCoords σ F d '' S))

/-- Characterization of membership in `zariskiClosure`. -/
theorem mem_zariskiClosure_iff {d : ℕ}
    {S : Set (MvPolynomial.homogeneousSubmodule σ F d)}
    {f : MvPolynomial.homogeneousSubmodule σ F d} :
    f ∈ zariskiClosure d S ↔
      homogCoords σ F d f ∈
        MvPolynomial.zeroLocus F (MvPolynomial.vanishingIdeal F (homogCoords σ F d '' S)) :=
  Iff.rfl

/-- Every subset is contained in its Zariski closure. -/
theorem subset_zariskiClosure {d : ℕ} (S : Set (MvPolynomial.homogeneousSubmodule σ F d)) :
    S ⊆ zariskiClosure d S := by
  intro f hf
  exact MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨f, hf, rfl⟩

/-- The Zariski closure of any subset is Zariski closed. -/
theorem isZariskiClosed_zariskiClosure {d : ℕ}
    (S : Set (MvPolynomial.homogeneousSubmodule σ F d)) :
    IsZariskiClosed d (zariskiClosure d S) := by
  refine ⟨MvPolynomial.vanishingIdeal F (homogCoords σ F d '' S), ?_⟩
  exact Set.image_preimage_eq _ (homogCoords σ F d).surjective

/-- Minimality of the Zariski closure: if `S ⊆ Z` and `Z` is Zariski closed, then
`zariskiClosure d S ⊆ Z`. -/
theorem zariskiClosure_minimal {d : ℕ}
    {S Z : Set (MvPolynomial.homogeneousSubmodule σ F d)}
    (hSZ : S ⊆ Z) (hZ : IsZariskiClosed d Z) :
    zariskiClosure d S ⊆ Z := by
  obtain ⟨I, hI⟩ := hZ
  intro f hf
  have hsub : homogCoords σ F d '' S ⊆ MvPolynomial.zeroLocus F I := by
    rw [← hI]
    exact Set.image_mono hSZ
  have hI_le : I ≤ MvPolynomial.vanishingIdeal F (homogCoords σ F d '' S) :=
    MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.mp hsub
  have hmem : homogCoords σ F d f ∈ MvPolynomial.zeroLocus F I :=
    MvPolynomial.zeroLocus_anti_mono hI_le hf
  rw [← hI] at hmem
  obtain ⟨g, hg, hfg⟩ := hmem
  exact (homogCoords σ F d).injective hfg ▸ hg

/-- Monotonicity of Zariski closure. -/
theorem zariskiClosure_mono {d : ℕ}
    {S T : Set (MvPolynomial.homogeneousSubmodule σ F d)} (h : S ⊆ T) :
    zariskiClosure d S ⊆ zariskiClosure d T :=
  zariskiClosure_minimal (h.trans (subset_zariskiClosure T)) (isZariskiClosed_zariskiClosure T)

/-- A Zariski-closed set equals its own Zariski closure. -/
theorem zariskiClosure_eq_self {d : ℕ}
    {S : Set (MvPolynomial.homogeneousSubmodule σ F d)} (hS : IsZariskiClosed d S) :
    zariskiClosure d S = S :=
  Set.Subset.antisymm (zariskiClosure_minimal Set.Subset.rfl hS) (subset_zariskiClosure S)

/-- `Set.univ` is Zariski closed. -/
theorem isZariskiClosed_univ (d : ℕ) :
    IsZariskiClosed (σ := σ) (F := F) d Set.univ := by
  refine ⟨⊥, ?_⟩
  rw [MvPolynomial.zeroLocus_bot, Set.image_univ_of_surjective (homogCoords σ F d).surjective]
  rfl

private lemma aeval_eq_eval_self {τ : Type*} (x : τ → F) (P : MvPolynomial τ F) :
    aeval (R := F) x P = eval x P := by
  rw [aeval_def, Algebra.algebraMap_self]
  rfl

/-- Preimages of Zariski-closed sets under `F`-linear maps between homogeneous components are
Zariski closed. -/
theorem isZariskiClosed_preimage_linearMap {σ₁ σ₂ : Type*} [Fintype σ₁] [Fintype σ₂] {d₁ d₂ : ℕ}
    (L : MvPolynomial.homogeneousSubmodule σ₁ F d₁ →ₗ[F]
      MvPolynomial.homogeneousSubmodule σ₂ F d₂)
    {Z : Set (MvPolynomial.homogeneousSubmodule σ₂ F d₂)}
    (hZ : IsZariskiClosed d₂ Z) :
    IsZariskiClosed d₁ (L ⁻¹' Z) := by
  classical
  obtain ⟨I, hI⟩ := hZ
  let Lc : (HomogMonomial σ₁ d₁ → F) →ₗ[F] (HomogMonomial σ₂ d₂ → F) :=
    (homogCoords σ₂ F d₂).toLinearMap.comp (L.comp (homogCoords σ₁ F d₁).symm.toLinearMap)
  let pullPoly : MvPolynomial (HomogMonomial σ₂ d₂) F →ₐ[F]
      MvPolynomial (HomogMonomial σ₁ d₁) F :=
    aeval fun m₂ ↦ ∑ m₁ : HomogMonomial σ₁ d₁, C (Lc (Pi.single m₁ 1) m₂) * X m₁
  have hpull_eval : ∀ (v : HomogMonomial σ₁ d₁ → F)
      (P : MvPolynomial (HomogMonomial σ₂ d₂) F),
      eval v (pullPoly P) = eval (Lc v) P := by
    intro v P
    have hcomp : (eval v).comp pullPoly.toRingHom = eval (Lc v) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [pullPoly]
      · intro m₂
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          pullPoly, aeval_X, map_sum, map_mul, eval_C, eval_X]
        have hv : v = ∑ m₁ : HomogMonomial σ₁ d₁, v m₁ • Pi.single m₁ (1 : F) := by
          ext m; simp [Pi.single_apply]
        conv_rhs => rw [hv, map_sum]
        simp [mul_comm]
    exact RingHom.congr_fun hcomp P
  refine ⟨I.map pullPoly.toRingHom, ?_⟩
  ext v
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro Q hQ
    have hmem : homogCoords σ₂ F d₂ (L f) ∈ MvPolynomial.zeroLocus F I := by
      rw [← hI]; exact ⟨L f, hf, rfl⟩
    have hLc : Lc (homogCoords σ₁ F d₁ f) = homogCoords σ₂ F d₂ (L f) := by
      simp [Lc]
    have hle : I.map pullPoly.toRingHom ≤
        MvPolynomial.vanishingIdeal F {homogCoords σ₁ F d₁ f} := by
      rw [Ideal.map_le_iff_le_comap]
      intro P hP
      rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      change aeval (homogCoords σ₁ F d₁ f) (pullPoly P) = 0
      rw [aeval_eq_eval_self, hpull_eval, hLc, ← aeval_eq_eval_self]
      exact hmem P hP
    exact hle hQ _ rfl
  · intro hv
    refine ⟨(homogCoords σ₁ F d₁).symm v, ?_, (homogCoords σ₁ F d₁).apply_symm_apply v⟩
    have hLc_mem : Lc v ∈ MvPolynomial.zeroLocus F I := by
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro P hP
      have hQ : pullPoly P ∈ I.map pullPoly.toRingHom := Ideal.mem_map_of_mem _ hP
      have h0 : aeval v (pullPoly P) = 0 := hv (pullPoly P) hQ
      rw [aeval_eq_eval_self, hpull_eval, ← aeval_eq_eval_self] at h0
      exact h0
    rw [← hI] at hLc_mem
    obtain ⟨g, hg, hge⟩ := hLc_mem
    have heq : L ((homogCoords σ₁ F d₁).symm v) = g :=
      (homogCoords σ₂ F d₂).injective (by simpa [Lc] using hge.symm)
    change L ((homogCoords σ₁ F d₁).symm v) ∈ Z
    rwa [heq]

/-- A subset of `Projectivization F R_d` is projectively Zariski closed if it is cut out by a
homogeneous ideal in the homogeneous coordinate ring of `R_d`. -/
def IsProjZariskiClosed (d : ℕ)
    (S : Set (Projectivization F (MvPolynomial.homogeneousSubmodule σ F d))) : Prop :=
  ∃ I : Ideal (MvPolynomial (HomogMonomial σ d) F),
    (∀ P ∈ I, ∀ n : ℕ, homogeneousComponent n P ∈ I) ∧
    ∀ p : Projectivization F (MvPolynomial.homogeneousSubmodule σ F d),
      p ∈ S ↔ ∀ P ∈ I, eval (homogCoords σ F d p.rep) P = 0

/-- For a scaling-invariant cone `C ⊆ R_d` over an infinite field `F`, affine Zariski closedness
of `C` implies projective Zariski closedness of its projectivization `{[g] ∈ ℙ(R_d) : g ∈ C}`. -/
theorem isProjZariskiClosed_of_cone_isZariskiClosed [Infinite F] {d : ℕ}
    {C : Set (MvPolynomial.homogeneousSubmodule σ F d)}
    (hcone : ∀ (c : F) (g : MvPolynomial.homogeneousSubmodule σ F d),
      c ≠ 0 → g ∈ C → c • g ∈ C)
    (hclosed : IsZariskiClosed d C) :
    IsProjZariskiClosed d
      {p : Projectivization F (MvPolynomial.homogeneousSubmodule σ F d) | p.rep ∈ C} := by
  classical
  let J := MvPolynomial.vanishingIdeal F (homogCoords σ F d '' C)
  have hJ_hom : ∀ P ∈ J, ∀ n : ℕ, homogeneousComponent n P ∈ J := by
    intro P hP n
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [aeval_eq_eval_self]
    let q : Polynomial F :=
      ∑ k ∈ Finset.range (P.totalDegree + 1),
        Polynomial.C (eval (homogCoords σ F d g) (homogeneousComponent k P)) * Polynomial.X ^ k
    have hq_eval : ∀ c : F, c ≠ 0 → q.eval c = 0 := by
      intro c hc
      have hcg : c • g ∈ C := hcone c g hc hg
      have hPcg : eval (homogCoords σ F d (c • g)) P = 0 := by
        rw [← aeval_eq_eval_self]
        exact hP (homogCoords σ F d (c • g)) ⟨c • g, hcg, rfl⟩
      have hdecomp : P = ∑ k ∈ Finset.range (P.totalDegree + 1), homogeneousComponent k P :=
        (sum_homogeneousComponent P).symm
      calc
        q.eval c = ∑ k ∈ Finset.range (P.totalDegree + 1),
            eval (homogCoords σ F d g) (homogeneousComponent k P) * c ^ k := by
          change Polynomial.evalRingHom c q = _
          simp [q, map_sum]
        _ = ∑ k ∈ Finset.range (P.totalDegree + 1),
            eval (c • homogCoords σ F d g) (homogeneousComponent k P) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [(homogeneousComponent_isHomogeneous k P).eval_smul c, mul_comm]
        _ = eval (homogCoords σ F d (c • g)) P := by
          rw [map_smul]
          conv_rhs => rw [hdecomp, map_sum]
        _ = 0 := hPcg
    have hq_zero : q = 0 := by
      by_contra hqne
      have hset : {c : F | c ≠ 0} = Set.univ \ {0} := by ext c; simp
      have hinf : Set.Infinite {c : F | c ≠ 0} := by
        rw [hset]
        exact (Set.infinite_univ (α := F)).sdiff (Set.finite_singleton 0)
      have hsub : {c : F | c ≠ 0} ⊆ (q.roots.toFinset : Set F) := by
        intro c hc
        simp [Polynomial.mem_roots hqne, Polynomial.IsRoot.def, hq_eval c hc]
      exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
    by_cases hn : n ≤ P.totalDegree
    · have hcoeff : Polynomial.lcoeff F n q = 0 := by rw [hq_zero, map_zero]
      simp only [q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
      rw [Finset.sum_eq_single n] at hcoeff
      · simpa using hcoeff
      · intro k _ hkn
        split_ifs with hk
        · exact absurd hk.symm hkn
        · rfl
      · intro hn'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hn'
    · have hzero : homogeneousComponent n P = 0 :=
        homogeneousComponent_eq_zero n P (by omega)
      rw [hzero, map_zero]
  refine ⟨J, hJ_hom, fun p ↦ ?_⟩
  constructor
  · intro hp P hP
    rw [← aeval_eq_eval_self]
    exact hP (homogCoords σ F d p.rep) ⟨p.rep, hp, rfl⟩
  · intro hp
    have hmem : p.rep ∈ zariskiClosure d C := by
      intro P hP
      rw [aeval_eq_eval_self]
      exact hp P hP
    rwa [zariskiClosure_eq_self hclosed] at hmem

/-- `HasBorderOneCutWidth k d f r` holds when `f ∈ R_d` lies in the Zariski closure of the locus
`{g ∈ R_d | HasOneCutWidth k d g r}`. -/
def HasBorderOneCutWidth (k d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  ∃ hf : f.IsHomogeneous d,
    ⟨f, hf⟩ ∈ zariskiClosure d
      {g : MvPolynomial.homogeneousSubmodule σ F d | HasOneCutWidth k d g.1 r}

/-- Characterization of `HasBorderOneCutWidth`. -/
theorem hasBorderOneCutWidth_iff {k d r : ℕ} {f : MvPolynomial σ F} :
    HasBorderOneCutWidth k d f r ↔
      ∃ hf : f.IsHomogeneous d,
        ⟨f, hf⟩ ∈ zariskiClosure d
          {g : MvPolynomial.homogeneousSubmodule σ F d | HasOneCutWidth k d g.1 r} :=
  Iff.rfl

/-- The border restricted strength `\underline{C}_k(f)` (`Definition 2.1`, `def:complexities`,
`main.tex:238`). -/
def borderOneCutComplexity (k d : ℕ) (f : MvPolynomial σ F) : ℕ :=
  sInf {r : ℕ | HasBorderOneCutWidth k d f r}

/-- `HasBorderTwoCutWidth k l d f r` holds when `f ∈ R_d` lies in the Zariski closure of the locus
`{g ∈ R_d | HasTwoCutWidth k l d g r}`. -/
def HasBorderTwoCutWidth (k l d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  ∃ hf : f.IsHomogeneous d,
    ⟨f, hf⟩ ∈ zariskiClosure d
      {g : MvPolynomial.homogeneousSubmodule σ F d | HasTwoCutWidth k l d g.1 r}

/-- Characterization of `HasBorderTwoCutWidth`. -/
theorem hasBorderTwoCutWidth_iff {k l d r : ℕ} {f : MvPolynomial σ F} :
    HasBorderTwoCutWidth k l d f r ↔
      ∃ hf : f.IsHomogeneous d,
        ⟨f, hf⟩ ∈ zariskiClosure d
          {g : MvPolynomial.homogeneousSubmodule σ F d | HasTwoCutWidth k l d g.1 r} :=
  Iff.rfl

/-- The border two-cut coherence complexity `\underline{C}_{k,ℓ}(f)` (`Definition 2.1`,
`def:complexities`, `main.tex:238`). -/
def borderTwoCutComplexity (k l d : ℕ) (f : MvPolynomial σ F) : ℕ :=
  sInf {r : ℕ | HasBorderTwoCutWidth k l d f r}

/-- Monotonicity of `HasBorderOneCutWidth`. -/
theorem HasBorderOneCutWidth.mono {k d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasBorderOneCutWidth k d f r₁) (hle : r₁ ≤ r₂) :
    HasBorderOneCutWidth k d f r₂ := by
  obtain ⟨hf, hmem⟩ := h
  have hsub :
      {g : MvPolynomial.homogeneousSubmodule σ F d | HasOneCutWidth k d g.1 r₁} ⊆
      {g : MvPolynomial.homogeneousSubmodule σ F d | HasOneCutWidth k d g.1 r₂} :=
    fun _ hg ↦ hg.mono hle
  exact ⟨hf, zariskiClosure_mono hsub hmem⟩

/-- Monotonicity of `HasBorderTwoCutWidth`. -/
theorem HasBorderTwoCutWidth.mono {k l d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasBorderTwoCutWidth k l d f r₁) (hle : r₁ ≤ r₂) :
    HasBorderTwoCutWidth k l d f r₂ := by
  obtain ⟨hf, hmem⟩ := h
  have hsub :
      {g : MvPolynomial.homogeneousSubmodule σ F d | HasTwoCutWidth k l d g.1 r₁} ⊆
      {g : MvPolynomial.homogeneousSubmodule σ F d | HasTwoCutWidth k l d g.1 r₂} :=
    fun _ hg ↦ hg.mono hle
  exact ⟨hf, zariskiClosure_mono hsub hmem⟩

/-- Ordinary one-cut width implies border one-cut width. -/
theorem HasOneCutWidth.toBorder {k d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (h : HasOneCutWidth k d f r) :
    HasBorderOneCutWidth k d f r :=
  ⟨hf, subset_zariskiClosure _ h⟩

/-- Ordinary two-cut width implies border two-cut width. -/
theorem HasTwoCutWidth.toBorder {k l d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (h : HasTwoCutWidth k l d f r) :
    HasBorderTwoCutWidth k l d f r :=
  ⟨hf, subset_zariskiClosure _ h⟩

/-- Border one-cut complexity is bounded above by ordinary one-cut complexity. -/
theorem borderOneCutComplexity_le_oneCutComplexity {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    borderOneCutComplexity k d f ≤ oneCutComplexity k d f :=
  Nat.sInf_le ((hasOneCutWidth_oneCutComplexity hf hk).toBorder hf)

/-- Border two-cut complexity is bounded above by ordinary two-cut complexity. -/
theorem borderTwoCutComplexity_le_twoCutComplexity {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    borderTwoCutComplexity k l d f ≤ twoCutComplexity k l d f :=
  Nat.sInf_le ((hasTwoCutWidth_twoCutComplexity hf hkl hld).toBorder hf)

/-- A homogeneous polynomial attains its `borderOneCutComplexity`. -/
theorem hasBorderOneCutWidth_borderOneCutComplexity {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    HasBorderOneCutWidth k d f (borderOneCutComplexity k d f) := by
  have hne : {r : ℕ | HasBorderOneCutWidth k d f r}.Nonempty :=
    ⟨oneCutComplexity k d f, (hasOneCutWidth_oneCutComplexity hf hk).toBorder hf⟩
  exact Nat.sInf_mem hne

/-- A homogeneous polynomial attains its `borderTwoCutComplexity`. -/
theorem hasBorderTwoCutWidth_borderTwoCutComplexity {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    HasBorderTwoCutWidth k l d f (borderTwoCutComplexity k l d f) := by
  have hne : {r : ℕ | HasBorderTwoCutWidth k l d f r}.Nonempty :=
    ⟨twoCutComplexity k l d f, (hasTwoCutWidth_twoCutComplexity hf hkl hld).toBorder hf⟩
  exact Nat.sInf_mem hne

/-- Characterization of `borderOneCutComplexity k d f ≤ r`. -/
theorem borderOneCutComplexity_le_iff {k d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    borderOneCutComplexity k d f ≤ r ↔ HasBorderOneCutWidth k d f r :=
  ⟨fun h ↦ (hasBorderOneCutWidth_borderOneCutComplexity hf hk).mono h,
    fun h ↦ Nat.sInf_le h⟩

/-- Characterization of `borderTwoCutComplexity k l d f ≤ r`. -/
theorem borderTwoCutComplexity_le_iff {k l d r : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    borderTwoCutComplexity k l d f ≤ r ↔ HasBorderTwoCutWidth k l d f r :=
  ⟨fun h ↦ (hasBorderTwoCutWidth_borderTwoCutComplexity hf hkl hld).mono h,
    fun h ↦ Nat.sInf_le h⟩

/-- The zero polynomial has border one-cut complexity `0`. -/
@[simp]
theorem borderOneCutComplexity_zero (k d : ℕ) :
    borderOneCutComplexity k d (0 : MvPolynomial σ F) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le
    ⟨isHomogeneous_zero σ F d, subset_zariskiClosure _
      ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩⟩

/-- The zero polynomial has border two-cut complexity `0`. -/
@[simp]
theorem borderTwoCutComplexity_zero (k l d : ℕ) :
    borderTwoCutComplexity k l d (0 : MvPolynomial σ F) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le
    ⟨isHomogeneous_zero σ F d, subset_zariskiClosure _
      ⟨Fin.elim0, fun i ↦ i.elim0, Fin.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩⟩

end Zariski

/-! ### Constant-coefficient directional derivatives and `Δ_2(f)` -/

section DirectionalDerivative

variable {σ F : Type*} [CommSemiring F]

/-- The constant-coefficient directional derivative `∂_u` along `u : σ → F`, defined as the
`F`-derivation sending `X i` to `C (u i)`. -/
def dirDeriv (u : σ → F) : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) :=
  MvPolynomial.mkDerivation F fun i ↦ C (u i)

@[simp]
theorem dirDeriv_X (u : σ → F) (i : σ) :
    dirDeriv u (X i) = C (u i) :=
  MvPolynomial.mkDerivation_X _ _ _

/-- `dirDeriv u` vanishes on constant polynomials. -/
theorem dirDeriv_C (u : σ → F) (a : F) :
    dirDeriv u (C a) = 0 :=
  Derivation.map_algebraMap (dirDeriv u) a

private lemma dirDeriv_eq_sum_vars (u : σ → F) (g : MvPolynomial σ F) :
    dirDeriv u g = ∑ i ∈ g.vars, C (u i) * pderiv i g := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, hp, hq]
    have h1 : ∑ i ∈ p.vars, C (u i) * pderiv i p =
        ∑ i ∈ (p + q).vars ∪ p.vars ∪ q.vars, C (u i) * pderiv i p := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    have h2 : ∑ i ∈ q.vars, C (u i) * pderiv i q =
        ∑ i ∈ (p + q).vars ∪ p.vars ∪ q.vars, C (u i) * pderiv i q := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_union_right _ hi) fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    have h3 : ∑ i ∈ (p + q).vars, C (u i) * pderiv i (p + q) =
        ∑ i ∈ (p + q).vars ∪ p.vars ∪ q.vars, C (u i) * pderiv i (p + q) := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, mul_add]
  | mul_X p j hp =>
    rw [Derivation.leibniz, dirDeriv_X, hp]
    have h1 : ∑ i ∈ p.vars, C (u i) * pderiv i p =
        ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i p := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    have h2 : ∑ i ∈ (p * X j).vars, C (u i) * pderiv i (p * X j) =
        ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i (p * X j) := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))
        fun i _ hi ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    rw [h1, h2]
    have hsplit : ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i (p * X j) =
        (∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * pderiv i p) * X j +
          ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * (p * pderiv i (X j)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_mul]
      ring
    rw [hsplit]
    have hsingle : ∑ i ∈ insert j ((p * X j).vars ∪ p.vars), C (u i) * (p * pderiv i (X j)) =
        p • C (u j) := by
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self, mul_one, smul_eq_mul, mul_comm]
      · intro i _ hij
        rw [pderiv_X_of_ne (Ne.symm hij), mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_insert_self j _) hj
    rw [hsingle]
    simp [smul_eq_mul, mul_comm, add_comm]

/-- Formula for `dirDeriv u f` as a finite linear combination of partial derivatives when `σ` is
finite. -/
theorem dirDeriv_eq_sum_pderiv [Fintype σ] (u : σ → F) (f : MvPolynomial σ F) :
    dirDeriv u f = ∑ i : σ, C (u i) * pderiv i f := by
  classical
  rw [dirDeriv_eq_sum_vars]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [pderiv_eq_zero_of_notMem_vars hi, mul_zero]

/-- `dirDeriv u` decreases homogeneity degree by `1`. -/
theorem isHomogeneous_dirDeriv {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (u : σ → F) :
    (dirDeriv u f).IsHomogeneous (d - 1) := by
  classical
  rw [dirDeriv_eq_sum_vars]
  exact IsHomogeneous.sum _ _ (d - 1) fun i _ ↦ (hf.pderiv).C_mul (u i)

/-- The square directional derivative `∂_u^2 f`. -/
def dirDerivSq (u : σ → F) (f : MvPolynomial σ F) : MvPolynomial σ F :=
  dirDeriv u (dirDeriv u f)

/-- Evaluation equation for `dirDerivSq`. -/
theorem dirDerivSq_apply (u : σ → F) (f : MvPolynomial σ F) :
    dirDerivSq u f = dirDeriv u (dirDeriv u f) := by
  rfl

/-- `dirDerivSq u` is `F`-linear. -/
def dirDerivSqLinear (u : σ → F) : MvPolynomial σ F →ₗ[F] MvPolynomial σ F :=
  (dirDeriv u).toLinearMap.comp (dirDeriv u).toLinearMap

@[simp]
theorem dirDerivSqLinear_apply (u : σ → F) (f : MvPolynomial σ F) :
    dirDerivSqLinear u f = dirDerivSq u f := by
  rfl

/-- `dirDerivSq u` decreases homogeneity degree by `2`. -/
theorem isHomogeneous_dirDerivSq {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (u : σ → F) :
    (dirDerivSq u f).IsHomogeneous (d - 2) := by
  simpa [dirDerivSq, Nat.sub_sub] using isHomogeneous_dirDeriv (isHomogeneous_dirDeriv hf u) u

/-- Restriction of `dirDerivSq u` to a linear map `R_d →ₗ[F] R_{d - 2}`. -/
def dirDerivSqHomog (u : σ → F) (d : ℕ) :
    MvPolynomial.homogeneousSubmodule σ F d →ₗ[F]
      MvPolynomial.homogeneousSubmodule σ F (d - 2) where
  toFun f := ⟨dirDerivSq u f.1, isHomogeneous_dirDerivSq f.2 u⟩
  map_add' f g := by ext; simp [dirDerivSq]
  map_smul' c f := by ext; simp [dirDerivSq]

@[simp]
theorem dirDerivSqHomog_apply (u : σ → F) (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule σ F d) :
    (dirDerivSqHomog u d f).1 = dirDerivSq u f.1 := by
  rfl

/-- `dirDerivSq u` vanishes on any homogeneous linear form. -/
theorem dirDerivSq_of_isHomogeneous_one {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 1) (u : σ → F) :
    dirDerivSq u f = 0 := by
  have h0 : (dirDeriv u f).IsHomogeneous 0 := isHomogeneous_dirDeriv hf u
  rw [dirDerivSq, eq_C_of_isHomogeneous_zero h0, dirDeriv_C]

/-- Second-order Leibniz rule for `dirDerivSq`. -/
theorem dirDerivSq_mul (u : σ → F) (f g : MvPolynomial σ F) :
    dirDerivSq u (f * g) =
      dirDerivSq u f * g + 2 * (dirDeriv u f * dirDeriv u g) + f * dirDerivSq u g := by
  simp only [dirDerivSq, Derivation.leibniz, map_add, smul_eq_mul]
  ring

/-- `dirDerivSq u` is additive in `f`. -/
theorem dirDerivSq_add (u : σ → F) (f g : MvPolynomial σ F) :
    dirDerivSq u (f + g) = dirDerivSq u f + dirDerivSq u g := by
  simp [dirDerivSq]

/-- `dirDerivSq u` commutes with finite sums. -/
theorem dirDerivSq_sum {ι : Type*} (u : σ → F) (s : Finset ι) (f : ι → MvPolynomial σ F) :
    dirDerivSq u (∑ i ∈ s, f i) = ∑ i ∈ s, dirDerivSq u (f i) := by
  simp [dirDerivSq, map_sum]

/-- For a homogeneous quadratic form `Q`, `∂_u^2 Q = 2 * C (eval u Q)` (`main.tex:568`). -/
theorem dirDerivSq_quadratic_eq_two_mul_eval {Q : MvPolynomial σ F}
    (hQ : Q.IsHomogeneous 2) (u : σ → F) :
    dirDerivSq u Q = C (2 * eval u Q) := by
  classical
  rw [Q.as_sum, dirDerivSq_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m.degree = 2 := degree_eq_of_mem_support hQ hm
  obtain ⟨m₁, m₂, hm12, hd1, hd2⟩ := exists_finsupp_add_degree hdeg (by omega : 1 ≤ 2)
  have hsingle : ∀ {s : σ →₀ ℕ}, s.degree = 1 → ∃ i : σ, s = Finsupp.single i 1 := by
    intro s hs
    have hne : s.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [Finsupp.degree_apply, h, Finset.sum_empty] at hs
      omega
    obtain ⟨i, hi⟩ := hne
    have hsi : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      have hle : s j ≤ ∑ k ∈ s.support, s k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      rw [Finsupp.single_eq_same]
      have : s j ≤ 1 := hle.trans_eq (by rw [← Finsupp.degree_apply]; exact hs)
      omega
    · simp only [Finsupp.single_apply, Ne.symm hji, ↓reduceIte]
      by_contra hne0
      have hj : j ∈ s.support := Finsupp.mem_support_iff.mpr hne0
      have hsj : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr hne0
      have hle : s i + s j ≤ ∑ k ∈ s.support, s k := by
        rw [← Finset.sum_pair (Ne.symm hji)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have : s i + s j ≤ 1 := hle.trans_eq (by rw [← Finsupp.degree_apply]; exact hs)
      omega
  obtain ⟨i, rfl⟩ := hsingle hd1
  obtain ⟨j, rfl⟩ := hsingle (by omega : m₂.degree = 1)
  have hmon : monomial m (Q.coeff m) = C (Q.coeff m) * (X i * X j) := by
    rw [← hm12, X, X, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]
  rw [hmon, dirDerivSq, Derivation.leibniz, dirDeriv_C, smul_zero, add_zero]
  simp only [smul_eq_mul, Derivation.leibniz, dirDeriv_X, dirDeriv_C, map_add, map_mul,
    mul_zero, add_zero, zero_add, eval_C, eval_X, map_ofNat]
  ring

/-- The maximal second-derivative slice rank `Δ_2(f) = max_{u ∈ V} C_1(∂_u^2 f)` for a quintic
`f ∈ R_5` (`eq:Delta-def`, `main.tex:278-280`). -/
def secondDerivSliceMax (f : MvPolynomial σ F) : ℕ :=
  sSup (Set.range fun u : σ → F ↦ oneCutComplexity 1 3 (dirDerivSq u f))

/-- The range `{C_1(∂_u^2 f) | u ∈ V}` is bounded above for any quintic `f` over a finite variable
set. -/
theorem bddAbove_secondDerivSliceRange [Finite σ] {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 5) :
    BddAbove (Set.range fun u : σ → F ↦ oneCutComplexity 1 3 (dirDerivSq u f)) := by
  have := Fintype.ofFinite σ
  refine ⟨Fintype.card σ, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact oneCutComplexity_one_le_card (isHomogeneous_dirDerivSq hf u) (by omega)

/-- For every direction `u`, `C_1(∂_u^2 f) ≤ Δ_2(f)`. -/
theorem oneCutComplexity_dirDerivSq_le_secondDerivSliceMax [Finite σ] {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 5) (u : σ → F) :
    oneCutComplexity 1 3 (dirDerivSq u f) ≤ secondDerivSliceMax f :=
  le_csSup (bddAbove_secondDerivSliceRange hf) ⟨u, rfl⟩

/-- `Δ_2(f) ≤ B` iff `C_1(∂_u^2 f) ≤ B` for every direction `u`. -/
theorem secondDerivSliceMax_le_iff [Finite σ] {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 5) {B : ℕ} :
    secondDerivSliceMax f ≤ B ↔ ∀ u : σ → F, oneCutComplexity 1 3 (dirDerivSq u f) ≤ B := by
  constructor
  · intro h u
    exact (oneCutComplexity_dirDerivSq_le_secondDerivSliceMax hf u).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact h u

/-- The zero quintic has `Δ_2(0) = 0`. -/
@[simp]
theorem secondDerivSliceMax_zero [Finite σ] :
    secondDerivSliceMax (0 : MvPolynomial σ F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [secondDerivSliceMax_le_iff (isHomogeneous_zero σ F 5)]
  intro u
  simp [dirDerivSq]

end DirectionalDerivative

end Papers.arxiv_2608_07611
