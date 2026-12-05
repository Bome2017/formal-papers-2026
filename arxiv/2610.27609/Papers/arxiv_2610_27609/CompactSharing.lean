module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_27609.AtomicSharing

/-!
# Compact Secret Sharing, Lemma 1, and Basic Multiplication Reduction

This module formalizes Section III.B of Kim, Pham, Kruglik, and Kiah,
*"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation"* (`arXiv:2610.27609v1`):
- **Definition 2** ($D$-compact sharing polynomial $g_a(X) = \tilde{a}(X) + F(X)\rho(X) +
  X^{2e-1} Z(X)$ and share vector $\langle a; D \rangle$, Eq. 6),
- **Lemma 1** (`lemma_1_compact_sharing`): $(D + 1)$-correctness, $(D - 2e + 2)$-privacy
  (both fibre-cardinality and `PMF` uniformity forms), and uniformity of $g_r(X)$ over
  $B[X]_{\le D}$ when $(r, \rho_r, Z_r)$ are chosen uniformly at random,
- **Section III.B 4-step basic multiplication gate reduction** (`basicMultStep1Msg`,
  `basicMult_step2_king_recovers`, `basicMult_step4_correct`, `basicMult_opening_uniform_pmf`).
-/

namespace Papers.arxiv_2610_27609

open scoped BigOperators Finset

public section

/-! ### 1. Section III.B — Definition 2 ($D$-Compact Sharing, Eq. 6) -/

section CompactSharingCommRing
variable {B : Type*} [CommRing B]

/-- The $D$-compact sharing polynomial
$g_a(X) = \tilde{a}(X) + F(X)\rho(X) + X^{2e-1} Z(X)$ (Definition 2, Eq. 6). -/
noncomputable def compactPoly (F : Polynomial B) (e : ℕ) (a : AdjoinRoot F)
    (ρ Z : Polynomial B) : Polynomial B :=
  polyRep F a + F * ρ + Polynomial.X ^ (2 * e - 1) * Z

lemma compactPoly_def (F : Polynomial B) (e : ℕ) (a : AdjoinRoot F) (ρ Z : Polynomial B) :
    compactPoly F e a ρ Z = polyRep F a + F * ρ + Polynomial.X ^ (2 * e - 1) * Z := by rfl

/-- The $D$-compact share vector $\langle a; D \rangle = (g_a(\alpha_i))_{i=1}^n \in B^n$
(Definition 2). -/
noncomputable def compactShare {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (ρ Z : Polynomial B) (i : Fin n) : B :=
  (compactPoly F e a ρ Z).eval (α i)

lemma compactShare_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (ρ Z : Polynomial B) :
    compactShare F e α a ρ Z = fun i ↦ (compactPoly F e a ρ Z).eval (α i) := by rfl

@[simp, grind =] lemma compactShare_apply {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (ρ Z : Polynomial B) (i : Fin n) :
    compactShare F e α a ρ Z i = (compactPoly F e a ρ Z).eval (α i) := by rfl

@[simp, grind =] lemma compactPoly_zero (F : Polynomial B) (e : ℕ) : compactPoly F e 0 0 0 = 0 := by
  simp [compactPoly]

@[simp, grind =] lemma compactPoly_add (F : Polynomial B) (e : ℕ) (a b : AdjoinRoot F)
    (ρ_a ρ_b Z_a Z_b : Polynomial B) :
    compactPoly F e (a + b) (ρ_a + ρ_b) (Z_a + Z_b) =
      compactPoly F e a ρ_a Z_a + compactPoly F e b ρ_b Z_b := by
  simp only [compactPoly, polyRep_add]; ring

@[simp, grind =] lemma compactPoly_neg (F : Polynomial B) (e : ℕ) (a : AdjoinRoot F)
    (ρ Z : Polynomial B) : compactPoly F e (-a) (-ρ) (-Z) = -compactPoly F e a ρ Z := by
  simp only [compactPoly, polyRep_neg]; ring

@[simp, grind =] lemma compactPoly_sub (F : Polynomial B) (e : ℕ) (a b : AdjoinRoot F)
    (ρ_a ρ_b Z_a Z_b : Polynomial B) :
    compactPoly F e (a - b) (ρ_a - ρ_b) (Z_a - Z_b) =
      compactPoly F e a ρ_a Z_a - compactPoly F e b ρ_b Z_b := by
  simp only [compactPoly, polyRep_sub]; ring

@[simp, grind =] lemma compactPoly_smul (F : Polynomial B) (e : ℕ) (c : B) (a : AdjoinRoot F)
    (ρ Z : Polynomial B) :
    compactPoly F e (c • a) (c • ρ) (c • Z) = c • compactPoly F e a ρ Z := by
  simp only [compactPoly, polyRep_smul, smul_add, mul_smul_comm]

@[grind =] lemma compactShare_zero {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (i : Fin n) : compactShare F e α 0 0 0 i = 0 := by simp [compactShare]

@[grind =] lemma compactShare_add {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a b : AdjoinRoot F) (ρ_a ρ_b Z_a Z_b : Polynomial B) (i : Fin n) :
    compactShare F e α (a + b) (ρ_a + ρ_b) (Z_a + Z_b) i =
      compactShare F e α a ρ_a Z_a i + compactShare F e α b ρ_b Z_b i := by
  simp [compactShare, compactPoly_add]

@[grind =] lemma compactShare_sub {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a b : AdjoinRoot F) (ρ_a ρ_b Z_a Z_b : Polynomial B) (i : Fin n) :
    compactShare F e α (a - b) (ρ_a - ρ_b) (Z_a - Z_b) i =
      compactShare F e α a ρ_a Z_a i - compactShare F e α b ρ_b Z_b i := by
  simp [compactShare, compactPoly_sub]

@[grind =] lemma compactShare_smul {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (c : B) (a : AdjoinRoot F) (ρ Z : Polynomial B) (i : Fin n) :
    compactShare F e α (c • a) (c • ρ) (c • Z) i = c * compactShare F e α a ρ Z i := by
  simp [compactShare, compactPoly_smul]

end CompactSharingCommRing

section CompactSharingNontrivial
variable {B : Type*} [CommRing B] [Nontrivial B]

/-- When $\deg F = e \ge 1$ and $\rho \in B[X]_{< e - 1}$, $\deg(\tilde{a} + F \rho) < 2e - 1$. -/
lemma degree_polyRep_add_mul_lt {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) {ρ : Polynomial B}
    (hρ : ρ ∈ Polynomial.degreeLT B (e - 1)) :
    (polyRep F a + F * ρ).degree < (2 * e - 1 : ℕ) := by
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (degree_polyRep_lt hF hF_deg a).trans_le ?_
    exact_mod_cast (by omega : e ≤ 2 * e - 1)
  · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    rw [Polynomial.degree_eq_natDegree hF.ne_zero, hF_deg]
    have hcast : ((e : ℕ) : WithBot ℕ) + ((e - 1 : ℕ) : WithBot ℕ) =
        ((2 * e - 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast (by omega : e + (e - 1) = 2 * e - 1)
    rw [← hcast]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp hρ)

/-- The low-degree part of `compactPoly F e a ρ Z` modulo $X^{2e-1}$ is $\tilde{a} + F \rho$. -/
@[simp, grind =] theorem compactPoly_mod_X_pow {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) {ρ : Polynomial B}
    (hρ : ρ ∈ Polynomial.degreeLT B (e - 1)) (Z : Polynomial B) :
    compactPoly F e a ρ Z %ₘ Polynomial.X ^ (2 * e - 1) = polyRep F a + F * ρ := by
  rw [compactPoly, Polynomial.add_modByMonic,
    Polynomial.self_mul_modByMonic (Polynomial.monic_X_pow (2 * e - 1)), add_zero,
    Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow (2 * e - 1)),
    Polynomial.degree_X_pow]
  exact degree_polyRep_add_mul_lt hF hF_deg he a hρ

@[simp, grind =] theorem extractLowCoeffs_compactPoly {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) {ρ : Polynomial B}
    (hρ : ρ ∈ Polynomial.degreeLT B (e - 1)) (Z : Polynomial B) :
    extractLowCoeffs (2 * e - 1) (compactPoly F e a ρ Z) = polyRep F a + F * ρ := by
  rw [extractLowCoeffs_def]
  exact compactPoly_mod_X_pow hF hF_deg he a hρ Z

@[grind =] theorem compactPoly_mod_X_pow_mod_F {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) {ρ : Polynomial B}
    (hρ : ρ ∈ Polynomial.degreeLT B (e - 1)) (Z : Polynomial B) :
    (compactPoly F e a ρ Z %ₘ Polynomial.X ^ (2 * e - 1)) %ₘ F = polyRep F a := by
  rw [compactPoly_mod_X_pow hF hF_deg he a hρ Z, Polynomial.add_modByMonic,
    Polynomial.self_mul_modByMonic hF, add_zero,
    (Polynomial.modByMonic_eq_self_iff hF).mpr]
  rw [Polynomial.degree_eq_natDegree hF.ne_zero, hF_deg]
  exact degree_polyRep_lt hF hF_deg a

/-- Decoding `compactPoly` via `decodePoly F e` recovers $a \in \mathrm{AdjoinRoot}\; F$. -/
@[simp, grind =] theorem decodePoly_compactPoly {F : Polynomial B} {e : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (a : AdjoinRoot F) {ρ : Polynomial B}
    (hρ : ρ ∈ Polynomial.degreeLT B (e - 1)) (Z : Polynomial B) :
    decodePoly F e (compactPoly F e a ρ Z) = a := by
  rw [decodePoly_def, compactPoly_mod_X_pow hF hF_deg he a hρ Z, map_add, map_mul,
    mk_polyRep hF, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- Degree bound for $D$-compact sharing (Definition 2, Eq. 6). -/
theorem compactPoly_mem_degreeLT {F : Polynomial B} {e D : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D) (a : AdjoinRoot F)
    {ρ Z : Polynomial B} (hρ : ρ ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z ∈ Polynomial.degreeLT B (D - (2 * e - 1) + 1)) :
    compactPoly F e a ρ Z ∈ Polynomial.degreeLT B (D + 1) := by
  refine Submodule.add_mem _ ?_ ?_
  · refine Polynomial.degreeLT_mono (show 2 * e - 1 ≤ D + 1 by omega) ?_
    exact Polynomial.mem_degreeLT.mpr (degree_polyRep_add_mul_lt hF hF_deg he a hρ)
  · rw [Polynomial.mem_degreeLT] at hZ ⊢
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    rw [Polynomial.degree_X_pow]
    have hcast : ((2 * e - 1 : ℕ) : WithBot ℕ) + ((D - (2 * e - 1) + 1 : ℕ) : WithBot ℕ) =
        ((D + 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast (by omega : (2 * e - 1) + (D - (2 * e - 1) + 1) = D + 1)
    rw [← hcast]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot hZ

theorem compactPoly_mem_degreeLE {F : Polynomial B} {e D : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D) (a : AdjoinRoot F)
    {ρ Z : Polynomial B} (hρ : ρ ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z ∈ Polynomial.degreeLE B (D - (2 * e - 1))) :
    compactPoly F e a ρ Z ∈ Polynomial.degreeLE B D := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE] at hZ ⊢
  exact compactPoly_mem_degreeLT hF hF_deg he hD a hρ hZ

theorem compactPoly_degree_lt {F : Polynomial B} {e D : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D) (a : AdjoinRoot F)
    {ρ Z : Polynomial B} (hρ : ρ ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z ∈ Polynomial.degreeLT B (D - (2 * e - 1) + 1)) :
    (compactPoly F e a ρ Z).degree < (D + 1 : ℕ) :=
  Polynomial.mem_degreeLT.mp (compactPoly_mem_degreeLT hF hF_deg he hD a hρ hZ)

theorem compactPoly_natDegree_le {F : Polynomial B} {e D : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D) (a : AdjoinRoot F)
    {ρ Z : Polynomial B} (hρ : ρ ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z ∈ Polynomial.degreeLT B (D - (2 * e - 1) + 1)) :
    (compactPoly F e a ρ Z).natDegree ≤ D := by
  have hlt := compactPoly_degree_lt hF hF_deg he hD a hρ hZ
  by_cases h0 : compactPoly F e a ρ Z = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0] at hlt
    have hlt' : (compactPoly F e a ρ Z).natDegree < D + 1 := by exact_mod_cast hlt
    omega

/-- The $B$-linear isomorphism
$\mathrm{AdjoinRoot}\; F \times B[X]_{< e - 1} \times B[X]_{< D - 2e + 2} \simeq_B B[X]_{< D + 1}$
sending $(r, \rho, Z)$ to the $D$-compact sharing polynomial $g_r(X)$ (uniformity in Lemma 1). -/
noncomputable def compactPolyEquiv {F : Polynomial B} {e D : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D) :
    (AdjoinRoot F × Polynomial.degreeLT B (e - 1) ×
      Polynomial.degreeLT B (D - (2 * e - 1) + 1)) ≃ₗ[B]
      Polynomial.degreeLT B (D + 1) where
  toFun p :=
    ⟨compactPoly F e p.1 p.2.1.1 p.2.2.1,
     compactPoly_mem_degreeLT hF hF_deg he hD p.1 p.2.1.2 p.2.2.2⟩
  map_add' p₁ p₂ :=
    Subtype.ext (compactPoly_add F e p₁.1 p₂.1 p₁.2.1.1 p₂.2.1.1 p₁.2.2.1 p₂.2.2.1)
  map_smul' c p := Subtype.ext (compactPoly_smul F e c p.1 p.2.1.1 p.2.2.1)
  invFun g :=
    (decodePoly F e g.1,
     ⟨(g.1 %ₘ Polynomial.X ^ (2 * e - 1)) /ₘ F,
      divByMonic_mem_degreeLT hF hF_deg
        (by
          have hcast : ((e + (e - 1) : ℕ) : WithBot ℕ) = (2 * e - 1 : ℕ) := by
            exact_mod_cast (by omega : e + (e - 1) = 2 * e - 1)
          rw [hcast, ← Polynomial.degree_X_pow (R := B) (2 * e - 1)]
          exact Polynomial.degree_modByMonic_lt g.1 (Polynomial.monic_X_pow (2 * e - 1)))⟩,
     ⟨g.1 /ₘ Polynomial.X ^ (2 * e - 1),
      divByMonic_mem_degreeLT (Polynomial.monic_X_pow (2 * e - 1))
        (Polynomial.natDegree_X_pow (2 * e - 1))
        (by
          have hcast :
              (((2 * e - 1) + (D - (2 * e - 1) + 1) : ℕ) : WithBot ℕ) = (D + 1 : ℕ) := by
            exact_mod_cast (by omega : (2 * e - 1) + (D - (2 * e - 1) + 1) = D + 1)
          rw [hcast]; exact Polynomial.mem_degreeLT.mp g.2)⟩)
  left_inv p := by
    rcases p with ⟨r, ρ, Z⟩
    have hmod_X := compactPoly_mod_X_pow hF hF_deg he r ρ.2 Z.1
    have hdiv_X : compactPoly F e r ρ.1 Z.1 /ₘ Polynomial.X ^ (2 * e - 1) = Z.1 := by
      refine (Polynomial.div_modByMonic_unique Z.1 (polyRep F r + F * ρ.1)
        (Polynomial.monic_X_pow (2 * e - 1)) ⟨rfl, ?_⟩).1
      rw [Polynomial.degree_X_pow]; exact degree_polyRep_add_mul_lt hF hF_deg he r ρ.2
    have hdiv_F : (polyRep F r + F * ρ.1) /ₘ F = ρ.1 := by
      refine (Polynomial.div_modByMonic_unique ρ.1 (polyRep F r) hF ⟨rfl, ?_⟩).1
      rw [Polynomial.degree_eq_natDegree hF.ne_zero, hF_deg]; exact degree_polyRep_lt hF hF_deg r
    refine Prod.ext (decodePoly_compactPoly hF hF_deg he r ρ.2 Z.1) (Prod.ext ?_ ?_)
    · apply Subtype.ext; dsimp; rw [hmod_X, hdiv_F]
    · exact Subtype.ext hdiv_X
  right_inv g := by
    apply Subtype.ext; dsimp [compactPoly]; rw [decodePoly_def]
    rw [polyRep_mk hF, Polynomial.modByMonic_add_div _ F,
      Polynomial.modByMonic_add_div g.1 (Polynomial.X ^ (2 * e - 1))]

@[simp, grind =] lemma compactPolyEquiv_apply {F : Polynomial B} {e D : ℕ} (hF : F.Monic)
    (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D)
    (p : AdjoinRoot F × Polynomial.degreeLT B (e - 1) ×
      Polynomial.degreeLT B (D - (2 * e - 1) + 1)) :
    (compactPolyEquiv hF hF_deg he hD p : Polynomial B) =
      compactPoly F e p.1 p.2.1.1 p.2.2.1 := by rfl

/-- Uniformity of $D$-compact sharing over a finite base ring $B$ (Lemma 1): uniform
$(r, \rho_r, Z_r)$ induces fibre cardinality $1$ at every polynomial in $B[X]_{\le D}$. -/
theorem compactPoly_uniform [Fintype B] {F : Polynomial B} {e D : ℕ} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D)
    (g : Polynomial.degreeLT B (D + 1)) :
    uniformFibreCard (compactPolyEquiv hF hF_deg he hD) g = 1 :=
  uniformFibreCard_equiv (compactPolyEquiv hF hF_deg he hD).toEquiv g

/-- `PMF` form of $D$-compact sharing uniformity (Lemma 1): uniform $(r, \rho_r, Z_r)$ induces the
uniform distribution over $B[X]_{< D + 1}$. -/
theorem compactPoly_uniform_pmf [Fintype B] {F : Polynomial B} {e D : ℕ} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D) :
    (uniformPMF _).map (compactPolyEquiv hF hF_deg he hD) =
      uniformPMF (Polynomial.degreeLT B (D + 1)) :=
  uniformPMF_map_equiv (compactPolyEquiv hF hF_deg he hD).toEquiv

end CompactSharingNontrivial

/-! ### 2. Section III.B — Lemma 1 (Correctness, Privacy, Uniformity) -/

section CompactSharingField
variable {B : Type*} [Field B]

/-- Lagrange interpolation of a $D$-compact share vector over $|S| \ge D + 1$ shares recovers
$g_a(X)$. -/
theorem interpolate_compactShare_eq_compactPoly {n : ℕ} {F : Polynomial B} {e D : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D)
    {S : Finset (Fin n)} (hS : D + 1 ≤ S.card) {α : Fin n → B} (hα : Set.InjOn α S)
    (a : AdjoinRoot F) {ρ Z : Polynomial B} (hρ : ρ ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z ∈ Polynomial.degreeLT B (D - (2 * e - 1) + 1)) :
    Lagrange.interpolate S α (compactShare F e α a ρ Z) = compactPoly F e a ρ Z := by
  symm
  refine Lagrange.eq_interpolate hα ((compactPoly_degree_lt hF hF_deg he hD a hρ hZ).trans_le ?_)
  exact_mod_cast hS

/-- Compact secret reconstruction from a subset $S \subseteq \mathrm{Fin}\; n$ of shares
(Definition 2). -/
noncomputable def reconstructCompact {n : ℕ} (F : Polynomial B) (e : ℕ) (S : Finset (Fin n))
    (α : Fin n → B) (y : Fin n → B) : AdjoinRoot F :=
  decodePoly F e (Lagrange.interpolate S α y)

lemma reconstructCompact_def {n : ℕ} (F : Polynomial B) (e : ℕ) (S : Finset (Fin n))
    (α : Fin n → B) (y : Fin n → B) :
    reconstructCompact F e S α y = decodePoly F e (Lagrange.interpolate S α y) := by rfl

/-- $(D + 1)$-correctness of $D$-compact sharing (Lemma 1). -/
theorem compactSharing_correct {n : ℕ} {F : Polynomial B} {e D : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D)
    {S : Finset (Fin n)} (hS : D + 1 ≤ S.card) {α : Fin n → B} (hα : Set.InjOn α S)
    (a : AdjoinRoot F) {ρ Z : Polynomial B} (hρ : ρ ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z ∈ Polynomial.degreeLT B (D - (2 * e - 1) + 1)) :
    reconstructCompact F e S α (compactShare F e α a ρ Z) = a := by
  rw [reconstructCompact,
    interpolate_compactShare_eq_compactPoly hF hF_deg he hD hS hα a hρ hZ,
    decodePoly_compactPoly hF hF_deg he a hρ Z]

/-- Bijection between `Polynomial.degreeLT B t` ($t = D - 2e + 2$) and $t$-party compact share
vectors `Fin t → B` for fixed $a$ and $\rho$ (Lemma 1 privacy). -/
noncomputable def compactNoiseShareEquiv {t : ℕ} (F : Polynomial B) (e : ℕ)
    {β : Fin t → B} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0)
    (a : AdjoinRoot F) (ρ : Polynomial B) : Polynomial.degreeLT B t ≃ (Fin t → B) :=
  (atomicNoiseEvalEquiv e hβ_inj hβ_ne).toEquiv.trans
    (Equiv.addLeft (fun i ↦ (polyRep F a + F * ρ).eval (β i)))

@[simp, grind =] lemma compactNoiseShareEquiv_apply {t : ℕ} (F : Polynomial B) (e : ℕ)
    {β : Fin t → B} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0)
    (a : AdjoinRoot F) (ρ : Polynomial B) (Z : Polynomial.degreeLT B t) (i : Fin t) :
    compactNoiseShareEquiv F e hβ_inj hβ_ne a ρ Z i =
      (compactPoly F e a ρ Z.1).eval (β i) := by
  simp [compactNoiseShareEquiv, compactPoly]

/-- $(D - 2e + 2)$-privacy uniqueness at the privacy threshold $t = D - 2e + 2$ (Lemma 1). -/
theorem compactSharing_private_unique {t : ℕ} (F : Polynomial B) (e : ℕ)
    {β : Fin t → B} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0)
    (a : AdjoinRoot F) (ρ : Polynomial B) (y : Fin t → B) :
    ∃! Z : Polynomial.degreeLT B t,
      ∀ i : Fin t, (compactPoly F e a ρ Z.1).eval (β i) = y i := by
  simp_rw [← compactNoiseShareEquiv_apply F e hβ_inj hβ_ne a ρ, ← funext_iff]
  exact (compactNoiseShareEquiv F e hβ_inj hβ_ne a ρ).bijective.existsUnique y

/-- Decomposition of the compact noise space `Polynomial.degreeLT B t` ($|T| \le t$) into the
coalition compact share vector on $T$ and the remaining $t - |T|$ noise coefficients. -/
noncomputable def compactCoalitionShareSplitEquiv {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) (ρ : Polynomial B) {T : Finset (Fin n)} (hT : T.card ≤ t) :
    Polynomial.degreeLT B t ≃ (T → B) × Polynomial.degreeLT B (t - T.card) :=
  (atomicCoalitionShareSplitEquiv F e hα_inj hα_ne a hT).trans
    (prodFstAddEquiv (Equiv.refl (T → B)) (fun _ i ↦ (F * ρ).eval (α i.1)))

@[simp, grind =] lemma compactCoalitionShareSplitEquiv_fst {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) (ρ : Polynomial B) {T : Finset (Fin n)} (hT : T.card ≤ t)
    (Z : Polynomial.degreeLT B t) (i : T) :
    (compactCoalitionShareSplitEquiv F e hα_inj hα_ne a ρ hT Z).1 i =
      compactShare F e α a ρ Z.1 i.1 := by
  simp only [compactCoalitionShareSplitEquiv, Equiv.trans_apply, prodFstAddEquiv_fst,
    Equiv.refl_apply, Pi.add_apply, atomicCoalitionShareSplitEquiv_fst,
    compactShare_apply, atomicShare_apply, compactPoly, atomicPoly_def, Polynomial.eval_add]
  ring

/-- $(D - 2e + 2)$-privacy of $D$-compact sharing over a finite base field $B$ (Lemma 1): for any
coalition $T \subseteq \mathrm{Fin}\; n$ of size $|T| \le t = D - 2e + 2$, any fixed $a$ and $\rho$,
and any target share vector $y : T \to B$, the fibre cardinality is $|B|^{t - |T|}$. -/
theorem compactSharing_private [Fintype B] {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) (ρ : Polynomial B) {T : Finset (Fin n)} (hT : T.card ≤ t) (y : T → B) :
    uniformFibreCard
      (fun Z : Polynomial.degreeLT B t ↦ fun i : T ↦ compactShare F e α a ρ Z.1 i.1) y =
      Fintype.card B ^ (t - T.card) := by
  refine (uniformFibreCard_eq_of_equiv _ Prod.fst
    (compactCoalitionShareSplitEquiv F e hα_inj hα_ne a ρ hT) (fun Z ↦ ?_) y).trans
    (uniformFibreCard_prod_fst_degreeLT (t - T.card) y)
  ext i; exact compactCoalitionShareSplitEquiv_fst F e hα_inj hα_ne a ρ hT Z i

/-- `PMF` uniformity form of $(D - 2e + 2)$-privacy for fixed $\rho$ (Lemma 1). -/
theorem compactSharing_private_pmf [Fintype B] {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) (ρ : Polynomial B) {T : Finset (Fin n)} (hT : T.card ≤ t) :
    (uniformPMF (Polynomial.degreeLT B t)).map
        (fun Z : Polynomial.degreeLT B t ↦ fun i : T ↦ compactShare F e α a ρ Z.1 i.1) =
      uniformPMF (T → B) := by
  ext y
  rw [uniformPMF_map_apply, compactSharing_private F e hα_inj hα_ne a ρ hT y, uniformPMF_apply]
  have hcard : Fintype.card (Polynomial.degreeLT B t) = Fintype.card B ^ t := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv B t).toEquiv, Fintype.card_fun,
      Fintype.card_fin]
  have hcardT : Fintype.card (T → B) = Fintype.card B ^ T.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [hcard, hcardT]
  have hpow : Fintype.card B ^ t = Fintype.card B ^ (t - T.card) * Fintype.card B ^ T.card := by
    rw [← pow_add, Nat.sub_add_cancel hT]
  have hpos : ((Fintype.card B ^ (t - T.card) : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have htop : ((Fintype.card B ^ (t - T.card) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hpow, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hpos) (Or.inl htop),
    ← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]

/-- Joint `(ρ, Z)` coalition share equivalence for $D$-compact sharing: maps
`B[X]_{< e - 1} × B[X]_{< t}` bijectively to `(T → B) × (B[X]_{< e - 1} × B[X]_{< t - |T|})`. -/
noncomputable def compactJointCoalitionSplitEquiv {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) {T : Finset (Fin n)} (hT : T.card ≤ t) :
    (Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B t) ≃
      (T → B) × (Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B (t - T.card)) where
  toFun p :=
    let q := compactCoalitionShareSplitEquiv F e hα_inj hα_ne a p.1.1 hT p.2
    (q.1, (p.1, q.2))
  invFun r :=
    (r.2.1, (compactCoalitionShareSplitEquiv F e hα_inj hα_ne a r.2.1.1 hT).symm (r.1, r.2.2))
  left_inv p := by
    dsimp only
    exact Prod.ext rfl
      ((compactCoalitionShareSplitEquiv F e hα_inj hα_ne a p.1.1 hT).left_inv p.2)
  right_inv r := by
    rcases r with ⟨r1, r21, r22⟩
    dsimp only
    rw [(compactCoalitionShareSplitEquiv F e hα_inj hα_ne a r21.1 hT).apply_symm_apply]

@[simp, grind =] lemma compactJointCoalitionSplitEquiv_fst {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) {T : Finset (Fin n)} (hT : T.card ≤ t)
    (p : Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B t) (i : T) :
    (compactJointCoalitionSplitEquiv F e hα_inj hα_ne a hT p).1 i =
      compactShare F e α a p.1.1 p.2.1 i.1 :=
  compactCoalitionShareSplitEquiv_fst F e hα_inj hα_ne a p.1.1 hT p.2 i

/-- Joint `PMF` uniformity form of $(D - 2e + 2)$-privacy over uniform
$(\rho, Z) \in B[X]_{< e - 1} \times B[X]_{< t}$ (Lemma 1). -/
theorem compactSharing_private_joint_pmf [Fintype B] {n t : ℕ} (F : Polynomial B) (e : ℕ)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (a : AdjoinRoot F) {T : Finset (Fin n)} (hT : T.card ≤ t) :
    (uniformPMF (Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B t)).map
        (fun p ↦ fun i : T ↦ compactShare F e α a p.1.1 p.2.1 i.1) =
      uniformPMF (T → B) := by
  ext y
  rw [uniformPMF_map_apply, uniformPMF_apply]
  set k : ℕ := Fintype.card B ^ (e - 1) * Fintype.card B ^ (t - T.card) with hk_def
  have hfib :
      uniformFibreCard
          (fun p : Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B t ↦
            fun i : T ↦ compactShare F e α a p.1.1 p.2.1 i.1) y = k := by
    refine (uniformFibreCard_eq_of_equiv _ Prod.fst
      (compactJointCoalitionSplitEquiv F e hα_inj hα_ne a hT) (fun p ↦ ?_) y).trans ?_
    · ext i; exact compactJointCoalitionSplitEquiv_fst F e hα_inj hα_ne a hT p i
    · classical
      rw [uniformFibreCard_def]
      have hbij :
          (Finset.univ.filter (fun q : (T → B) ×
            (Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B (t - T.card)) ↦
              q.1 = y)).card =
          Fintype.card (Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B (t - T.card)) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun q _ ↦ q.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro q₁ hq₁ q₂ hq₂ h2
          rw [Finset.mem_filter] at hq₁ hq₂
          exact Prod.ext (hq₁.2.trans hq₂.2.symm) h2
        · intro r _
          exact ⟨(y, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hbij, Fintype.card_prod,
        Fintype.card_congr (Polynomial.degreeLTEquiv B (e - 1)).toEquiv,
        Fintype.card_congr (Polynomial.degreeLTEquiv B (t - T.card)).toEquiv,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hk_def]
  have hdom :
      Fintype.card (Polynomial.degreeLT B (e - 1) × Polynomial.degreeLT B t) =
        k * Fintype.card B ^ T.card := by
    rw [Fintype.card_prod,
      Fintype.card_congr (Polynomial.degreeLTEquiv B (e - 1)).toEquiv,
      Fintype.card_congr (Polynomial.degreeLTEquiv B t).toEquiv,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hpow : Fintype.card B ^ t = Fintype.card B ^ (t - T.card) * Fintype.card B ^ T.card := by
      rw [← pow_add, Nat.sub_add_cancel hT]
    rw [hk_def, hpow, mul_assoc]
  have hcardT : Fintype.card (T → B) = Fintype.card B ^ T.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [hfib, hdom, hcardT]
  have hpos : (k : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by
      rw [hk_def]
      exact mul_ne_zero (pow_ne_zero _ Fintype.card_ne_zero) (pow_ne_zero _ Fintype.card_ne_zero))
  have htop : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_mul k (Fintype.card B ^ T.card), div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hpos) (Or.inl htop), ← mul_assoc,
    ENNReal.mul_inv_cancel hpos htop, one_mul]

/-- **Lemma 1** (`itw_bsss.tex`, Section III.B, lines 180–190): $D$-compact sharing satisfies:
1. $(D + 1)$-correctness: any subset $S$ of at least $D + 1$ parties reconstructs $a$;
2. $(D - 2e + 2)$-privacy: for every coalition $T$ of size $|T| \le D - 2e + 2$ and every secret
   $a \in \mathbb{F}$, the coalition shares under uniform $(\rho, Z)$ are uniformly distributed
   over $B^T$ (independent of $a$);
3. Uniformity of $g_a(X)$: if $(a, \rho, Z)$ are chosen uniformly at random, then $g_a(X)$ is
   uniformly distributed over $B[X]_{\le D}$. -/
theorem lemma_1_compact_sharing [Fintype B] {n e D : ℕ} {F : Polynomial B}
    [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hD : 2 * e - 1 ≤ D)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) :
    (∀ {S : Finset (Fin n)}, D + 1 ≤ S.card →
      ∀ (a : AdjoinRoot F) {ρ Z : Polynomial B},
        ρ ∈ Polynomial.degreeLT B (e - 1) →
        Z ∈ Polynomial.degreeLT B (D - (2 * e - 1) + 1) →
        reconstructCompact F e S α (compactShare F e α a ρ Z) = a) ∧
    (∀ {T : Finset (Fin n)}, T.card ≤ D - (2 * e - 1) + 1 → ∀ (a : AdjoinRoot F),
      (uniformPMF (Polynomial.degreeLT B (e - 1) ×
          Polynomial.degreeLT B (D - (2 * e - 1) + 1))).map
          (fun p ↦ fun i : T ↦ compactShare F e α a p.1.1 p.2.1 i.1) =
        uniformPMF (T → B)) ∧
    ((uniformPMF _).map (compactPolyEquiv hF hF_deg he hD) =
      uniformPMF (Polynomial.degreeLT B (D + 1))) := by
  refine ⟨?_, ?_, compactPoly_uniform_pmf hF hF_deg he hD⟩
  · intro S hS a ρ Z hρ hZ
    exact compactSharing_correct hF hF_deg he hD hS hα_inj.injOn a hρ hZ
  · intro T hT a
    exact compactSharing_private_joint_pmf F e hα_inj hα_ne a hT

/-! ### 3. Section III.B — 4-Step Basic Multiplication Gate Reduction -/

/-- Step 1 of the basic multiplication reduction (Section III.B, lines 194–200): party $P_i$ sends
$m_i = [a; d]_i [b; d]_i + \langle r; 2d \rangle_i \in B$ to $P_{\mathsf{king}}$. -/
noncomputable def basicMultStep1Msg {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (z_a : Polynomial B) (b : AdjoinRoot F) (z_b : Polynomial B)
    (r : AdjoinRoot F) (ρ_r Z_r : Polynomial B) (i : Fin n) : B :=
  atomicShare F e α a z_a i * atomicShare F e α b z_b i + compactShare F e α r ρ_r Z_r i

lemma basicMultStep1Msg_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (z_a : Polynomial B) (b : AdjoinRoot F) (z_b : Polynomial B)
    (r : AdjoinRoot F) (ρ_r Z_r : Polynomial B) (i : Fin n) :
    basicMultStep1Msg F e α a z_a b z_b r ρ_r Z_r i =
      atomicShare F e α a z_a i * atomicShare F e α b z_b i +
        compactShare F e α r ρ_r Z_r i := by rfl

@[simp, grind =] lemma basicMultStep1Msg_eq_eval {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a : AdjoinRoot F) (z_a : Polynomial B) (b : AdjoinRoot F) (z_b : Polynomial B)
    (r : AdjoinRoot F) (ρ_r Z_r : Polynomial B) (i : Fin n) :
    basicMultStep1Msg F e α a z_a b z_b r ρ_r Z_r i =
      (atomicPoly F e a z_a * atomicPoly F e b z_b + compactPoly F e r ρ_r Z_r).eval (α i) := by
  simp [basicMultStep1Msg]

/-- Step 2 interpolation (Section III.B): from $|S| \ge 2d + 1$ shares, $P_{\mathsf{king}}$
interpolates $f_a(X) f_b(X) + g_r(X)$. -/
theorem basicMult_step2_interpolate {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    {S : Finset (Fin n)} (hS : 2 * d + 1 ≤ S.card) {α : Fin n → B} (hα : Set.InjOn α S)
    (a : AdjoinRoot F) {z_a : Polynomial B}
    (hza : z_a ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (b : AdjoinRoot F) {z_b : Polynomial B}
    (hzb : z_b ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (r : AdjoinRoot F) {ρ_r Z_r : Polynomial B} (hρ : ρ_r ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z_r ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    Lagrange.interpolate S α (basicMultStep1Msg F e α a z_a b z_b r ρ_r Z_r) =
      atomicPoly F e a z_a * atomicPoly F e b z_b + compactPoly F e r ρ_r Z_r := by
  symm
  have hmem :
      atomicPoly F e a z_a * atomicPoly F e b z_b + compactPoly F e r ρ_r Z_r ∈
        Polynomial.degreeLT B (2 * d + 1) :=
    Submodule.add_mem _ (atomicPoly_mul_mem_degreeLT hF hF_deg hd a b hza hzb)
      (compactPoly_mem_degreeLT hF hF_deg he (by omega) r hρ hZ)
  refine (Lagrange.eq_interpolate hα ?_).trans ?_
  · refine (Polynomial.mem_degreeLT.mp hmem).trans_le ?_; exact_mod_cast hS
  · refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ ↦ ?_
    exact (basicMultStep1Msg_eq_eval F e α a z_a b z_b r ρ_r Z_r i).symm

/-- Step 2 polynomial decoding (Section III.B): applying `decodePoly F e` to
$f_a(X) f_b(X) + g_r(X)$ recovers $a b + r \in \mathrm{AdjoinRoot}\; F$. -/
@[grind =] theorem basicMult_step2_reconstruct {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e)
    (a b r : AdjoinRoot F) (z_a z_b : Polynomial B) {ρ_r : Polynomial B}
    (hρ : ρ_r ∈ Polynomial.degreeLT B (e - 1)) (Z_r : Polynomial B) :
    decodePoly F e (atomicPoly F e a z_a * atomicPoly F e b z_b + compactPoly F e r ρ_r Z_r) =
      a * b + r := by
  rw [decodePoly_add, decodePoly_atomicPoly_mul hF hF_deg he a b z_a z_b,
    decodePoly_compactPoly hF hF_deg he r hρ Z_r]

/-- Full Step 2 reconstruction by $P_{\mathsf{king}}$ from $|S| \ge 2d + 1$ shares recovers
$a b + r \in \mathrm{AdjoinRoot}\; F$. -/
theorem basicMult_step2_king_recovers {n : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    {S : Finset (Fin n)} (hS : 2 * d + 1 ≤ S.card) {α : Fin n → B} (hα : Set.InjOn α S)
    (a : AdjoinRoot F) {z_a : Polynomial B}
    (hza : z_a ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (b : AdjoinRoot F) {z_b : Polynomial B}
    (hzb : z_b ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (r : AdjoinRoot F) {ρ_r Z_r : Polynomial B} (hρ : ρ_r ∈ Polynomial.degreeLT B (e - 1))
    (hZ : Z_r ∈ Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    reconstructCompact F e S α (basicMultStep1Msg F e α a z_a b z_b r ρ_r Z_r) =
      a * b + r := by
  rw [reconstructCompact,
    basicMult_step2_interpolate hF hF_deg he hd hS hα a hza b hzb r hρ hZ,
    basicMult_step2_reconstruct hF hF_deg he a b r z_a z_b hρ Z_r]

/-- Steps 3 & 4 of the basic multiplication reduction (Section III.B): party $P_i$ locally
computes $[a b + r; d]_i - [r; d]_i$. -/
noncomputable def basicMultStep4Share {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a b r : AdjoinRoot F) (z_king z_r : Polynomial B) (i : Fin n) : B :=
  atomicShare F e α (a * b + r) z_king i - atomicShare F e α r z_r i

lemma basicMultStep4Share_def {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a b r : AdjoinRoot F) (z_king z_r : Polynomial B) (i : Fin n) :
    basicMultStep4Share F e α a b r z_king z_r i =
      atomicShare F e α (a * b + r) z_king i - atomicShare F e α r z_r i := by rfl

/-- Correctness of Step 4 of the basic multiplication reduction (Section III.B): subtracting
$[r; d]_i$ from $[a b + r; d]_i$ produces a valid $d$-atomic share of $a * b$. -/
@[simp, grind =] theorem basicMult_step4_correct {n : ℕ} (F : Polynomial B) (e : ℕ) (α : Fin n → B)
    (a b r : AdjoinRoot F) (z_king z_r : Polynomial B) (i : Fin n) :
    basicMultStep4Share F e α a b r z_king z_r i =
      atomicShare F e α (a * b) (z_king - z_r) i := by
  rw [basicMultStep4Share, ← atomicShare_sub, add_sub_cancel_right]

/-- Bijection between the compact mask space and `Polynomial.degreeLT B (2 * d + 1)` sending
$(r, \rho_r, Z_r)$ to the opened polynomial $f_a(X) f_b(X) + g_r(X)$. -/
noncomputable def basicMultOpeningEquiv {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (a : AdjoinRoot F) {z_a : Polynomial B}
    (hza : z_a ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (b : AdjoinRoot F) {z_b : Polynomial B}
    (hzb : z_b ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    (AdjoinRoot F × Polynomial.degreeLT B (e - 1) ×
      Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) ≃
      Polynomial.degreeLT B (2 * d + 1) :=
  (compactPolyEquiv hF hF_deg he (by omega : 2 * e - 1 ≤ 2 * d)).toEquiv.trans
    (Equiv.addLeft
      ⟨atomicPoly F e a z_a * atomicPoly F e b z_b,
       atomicPoly_mul_mem_degreeLT hF hF_deg hd a b hza hzb⟩)

@[simp, grind =] lemma basicMultOpeningEquiv_apply {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (a : AdjoinRoot F) {z_a : Polynomial B}
    (hza : z_a ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (b : AdjoinRoot F) {z_b : Polynomial B}
    (hzb : z_b ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (m : AdjoinRoot F × Polynomial.degreeLT B (e - 1) ×
      Polynomial.degreeLT B (2 * d - (2 * e - 1) + 1)) :
    (basicMultOpeningEquiv hF hF_deg he hd a hza b hzb m : Polynomial B) =
      atomicPoly F e a z_a * atomicPoly F e b z_b +
        compactPoly F e m.1 m.2.1.1 m.2.2.1 := by rfl

/-- Privacy of the opened polynomial in the basic multiplication reduction (Section III.B): uniform
$(r, \rho_r, Z_r)$ makes $f_a(X) f_b(X) + g_r(X)$ uniformly distributed over $B[X]_{\le 2d}$. -/
theorem basicMult_opening_uniform [Fintype B] {F : Polynomial B} {e d : ℕ} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (a : AdjoinRoot F) {z_a : Polynomial B}
    (hza : z_a ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (b : AdjoinRoot F) {z_b : Polynomial B}
    (hzb : z_b ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (p : Polynomial.degreeLT B (2 * d + 1)) :
    uniformFibreCard (basicMultOpeningEquiv hF hF_deg he hd a hza b hzb) p = 1 :=
  uniformFibreCard_equiv (basicMultOpeningEquiv hF hF_deg he hd a hza b hzb) p

/-- `PMF` form of privacy of the opened polynomial in the basic multiplication reduction
(Section III.B): uniform $(r, \rho_r, Z_r)$ induces `uniformPMF (Polynomial.degreeLT B (2 * d + 1))`
independently of $(a, z_a, b, z_b)$. -/
theorem basicMult_opening_uniform_pmf [Fintype B] {F : Polynomial B} {e d : ℕ}
    [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (a : AdjoinRoot F) {z_a : Polynomial B}
    (hza : z_a ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1))
    (b : AdjoinRoot F) {z_b : Polynomial B}
    (hzb : z_b ∈ Polynomial.degreeLT B (d - (2 * e - 1) + 1)) :
    (uniformPMF _).map (basicMultOpeningEquiv hF hF_deg he hd a hza b hzb) =
      uniformPMF (Polynomial.degreeLT B (2 * d + 1)) :=
  uniformPMF_map_equiv (basicMultOpeningEquiv hF hF_deg he hd a hza b hzb)

end CompactSharingField

end

end Papers.arxiv_2610_27609
