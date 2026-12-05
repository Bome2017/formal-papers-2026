module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.MixedEvenQuotient

/-!
# Invariant Eigenspaces of $\Gamma(\mathbb{Z}_2 \times \mathbb{Z}_{p_2})$

Constructs and analyzes the orthogonal complement `restSubmodule` to the 4-dimensional equitable
quotient subspace in `ZMod 2 × ZMod p₂ → ℝ` (`p₂` odd prime) and decomposes it into exact
adjacency eigenspaces for Section 7 of `arXiv:2603.19669v1` (*Structural and Spectral Properties
of Prime Order Element Graph of Finite Abelian Groups*):

1. **Rest-subspace adjacency action (`restSubmodule`, `restSubmodule_inv`)**: functions vanishing
   on `(0, 0)`, `(1, 0)` and summing to `0` on both `ZMod 2`-fibers form an invariant subspace on
   which adjacency acts via `f (a, b) ↦ -f (a, b) - f (a, -b) + f (a + 1, -b)`.
2. **Eigenspace decomposition (`negOneSubmodule`, `antiSubmodule`, `oneSubmodule`,
   `negThreeSubmodule`)**: `restSubmodule` splits as `negOneSubmodule ⊕ antiSubmodule` (with
   eigenvalue `-1` of dimension `p₂ - 2`), and `antiSubmodule` splits as `oneSubmodule ⊕
   negThreeSubmodule` (with eigenvalues `1` of dimension `(p₂ - 1) / 2` and `-3` of dimension
   `(p₂ - 3) / 2`).

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 7, lines 1614–1694 (completing the non-quotient eigenspace
  complement of the `4`-cell equitable partition of $\Gamma(\mathbb{Z}_{2p_2})$).
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Matrix Papers.arxiv_2603_19669

/-! ### 1. Rest Subspace and Exact `(-1)`-, `1`-, and `(-3)`-Eigenspaces -/

section InvariantSubspaces

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod_prime_neg_ne {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    {b : ZMod p₂} (hb : b ≠ 0) : -b ≠ b := fun h ↦ by
  have h2 : addOrderOf b ∣ 2 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm)
  have hp : addOrderOf b ∣ p₂ := by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard b
  have hcop : Nat.Coprime 2 p₂ := by simpa using coprime_two_pow_prime_pow hp₂ hp2 1 1
  exact hb (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h2 hp)))

/-- Orthogonal complement to the 4-cell equitable quotient subspace in `ZMod 2 × ZMod p₂ → ℝ`:
functions vanishing at `(0, 0)` and `(1, 0)` with zero sum along each `ZMod p₂`-fiber. -/
def restSubmodule (p₂ : ℕ) [NeZero p₂] : Submodule ℝ (ZMod 2 × ZMod p₂ → ℝ) where
  carrier := {f | f (0, 0) = 0 ∧ f (1, 0) = 0 ∧
    ∑ b : ZMod p₂, f (0, b) = 0 ∧ ∑ b : ZMod p₂, f (1, b) = 0}
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], by simp [hf.2.1, hg.2.1],
    by simp [Finset.sum_add_distrib, hf.2.2.1, hg.2.2.1],
    by simp [Finset.sum_add_distrib, hf.2.2.2, hg.2.2.2]⟩
  zero_mem' := ⟨rfl, rfl, by simp, by simp⟩
  smul_mem' _ _ hf := ⟨by simp [hf.1], by simp [hf.2.1],
    by simp [← Finset.mul_sum, hf.2.2.1], by simp [← Finset.mul_sum, hf.2.2.2]⟩

/-- Membership characterization for `restSubmodule`. -/
@[simp, grind =]
theorem mem_restSubmodule_iff {p₂ : ℕ} [NeZero p₂] (f : ZMod 2 × ZMod p₂ → ℝ) :
    f ∈ restSubmodule p₂ ↔
      f (0, 0) = 0 ∧ f (1, 0) = 0 ∧
        ∑ b : ZMod p₂, f (0, b) = 0 ∧ ∑ b : ZMod p₂, f (1, b) = 0 :=
  Iff.rfl

/-- The `(p₂ - 2)`-dimensional `(-1)`-eigenspace inside `restSubmodule p₂`, consisting of
fiber-symmetric functions `f (1, b) = f (0, b)`. -/
def negOneSubmodule (p₂ : ℕ) [NeZero p₂] : Submodule ℝ (ZMod 2 × ZMod p₂ → ℝ) where
  carrier := {f | f (0, 0) = 0 ∧ (∑ b : ZMod p₂, f (0, b) = 0) ∧
    ∀ b : ZMod p₂, f (1, b) = f (0, b)}
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], by simp [Finset.sum_add_distrib, hf.2.1, hg.2.1],
    fun b ↦ by simp [hf.2.2 b, hg.2.2 b]⟩
  zero_mem' := ⟨rfl, by simp, fun _ ↦ rfl⟩
  smul_mem' _ _ hf := ⟨by simp [hf.1], by simp [← Finset.mul_sum, hf.2.1],
    fun b ↦ by simp [hf.2.2 b]⟩

/-- The fiber-antisymmetric complement `f (1, b) = -f (0, b)` inside `restSubmodule p₂`. -/
def antiSubmodule (p₂ : ℕ) [NeZero p₂] : Submodule ℝ (ZMod 2 × ZMod p₂ → ℝ) where
  carrier := {f | f (0, 0) = 0 ∧ (∑ b : ZMod p₂, f (0, b) = 0) ∧
    ∀ b : ZMod p₂, f (1, b) = -f (0, b)}
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], by simp [Finset.sum_add_distrib, hf.2.1, hg.2.1],
    fun b ↦ by simp [hf.2.2 b, hg.2.2 b]; ring⟩
  zero_mem' := ⟨rfl, by simp, fun _ ↦ by simp⟩
  smul_mem' _ _ hf := ⟨by simp [hf.1], by simp [← Finset.mul_sum, hf.2.1],
    fun b ↦ by simp [hf.2.2 b]⟩

/-- The `((p₂ - 1) / 2)`-dimensional `1`-eigenspace inside `antiSubmodule p₂`, consisting of odd
fiber-antisymmetric functions `f (0, -b) = -f (0, b)`. -/
def oneSubmodule (p₂ : ℕ) : Submodule ℝ (ZMod 2 × ZMod p₂ → ℝ) where
  carrier := {f | f (0, 0) = 0 ∧ (∀ b : ZMod p₂, f (1, b) = -f (0, b)) ∧
    ∀ b : ZMod p₂, f (0, -b) = -f (0, b)}
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], fun b ↦ by simp [hf.2.1 b, hg.2.1 b]; ring,
    fun b ↦ by simp [hf.2.2 b, hg.2.2 b]; ring⟩
  zero_mem' := ⟨rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' _ _ hf := ⟨by simp [hf.1], fun b ↦ by simp [hf.2.1 b],
    fun b ↦ by simp [hf.2.2 b]⟩

/-- The `((p₂ - 3) / 2)`-dimensional `(-3)`-eigenspace inside `antiSubmodule p₂`, consisting of
even zero-sum fiber-antisymmetric functions `f (0, -b) = f (0, b)`. -/
def negThreeSubmodule (p₂ : ℕ) [NeZero p₂] : Submodule ℝ (ZMod 2 × ZMod p₂ → ℝ) where
  carrier := {f | f (0, 0) = 0 ∧ (∑ b : ZMod p₂, f (0, b) = 0) ∧
    (∀ b : ZMod p₂, f (1, b) = -f (0, b)) ∧ ∀ b : ZMod p₂, f (0, -b) = f (0, b)}
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], by simp [Finset.sum_add_distrib, hf.2.1, hg.2.1],
    fun b ↦ by simp [hf.2.2.1 b, hg.2.2.1 b]; ring,
    fun b ↦ by simp [hf.2.2.2 b, hg.2.2.2 b]⟩
  zero_mem' := ⟨rfl, by simp, fun _ ↦ by simp, fun _ ↦ rfl⟩
  smul_mem' _ _ hf := ⟨by simp [hf.1], by simp [← Finset.mul_sum, hf.2.1],
    fun b ↦ by simp [hf.2.2.1 b], fun b ↦ by simp [hf.2.2.2 b]⟩

private lemma mulVec_of_mem_rest {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj]
    {f : ZMod 2 × ZMod p₂ → ℝ} (hf : f ∈ restSubmodule p₂) (a : ZMod 2) (b : ZMod p₂) :
    ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ *ᵥ f) (a, b) =
      -f (a, b) - f (a, -b) + f (a + 1, -b) := by
  let G := poeAddGraph (ZMod 2 × ZMod p₂)
  have hsum_all : (G.adjMatrix ℝ *ᵥ f) (a, b) =
      (∑ y : ZMod p₂, if G.Adj (a, b) (a, y) then f (a, y) else 0) +
        (∑ y : ZMod p₂, if G.Adj (a, b) (a + 1, y) then f (a + 1, y) else 0) := by
    have hz2 : ∀ g : ZMod 2 → ℝ, ∑ c : ZMod 2, g c = g 0 + g 1 := fun g ↦ by
      rw [← Finset.add_sum_erase _ g (Finset.mem_univ (0 : ZMod 2)),
        show Finset.univ.erase (0 : ZMod 2) = {1} by decide, Finset.sum_singleton]
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Fintype.sum_prod_type]
    rcases zmod_two_cases a with rfl | rfl
    · exact hz2 _
    · rw [show (1 + 1 : ZMod 2) = 0 by decide, add_comm]; exact hz2 _
  have hf_zero : f (a, 0) = 0 ∧ f (a + 1, 0) = 0 := by
    rcases zmod_two_cases a with rfl | rfl <;> [exact ⟨hf.1, hf.2.1⟩; exact ⟨hf.2.1, hf.1⟩]
  have hf_sum : ∑ y : ZMod p₂, f (a, y) = 0 := by
    rcases zmod_two_cases a with rfl | rfl <;> [exact hf.2.2.1; exact hf.2.2.2]
  have ha1_ne : a ≠ a + 1 := by rcases zmod_two_cases a with rfl | rfl <;> decide
  have ha1_sum : a + (a + 1) = 1 := by rcases zmod_two_cases a with rfl | rfl <;> decide
  have haa_sum : a + a = 0 := by rcases zmod_two_cases a with rfl | rfl <;> decide
  rw [hsum_all]
  by_cases hb : b = 0
  · subst hb
    have h1 : (∑ y : ZMod p₂, if G.Adj (a, 0) (a, y) then f (a, y) else 0) = 0 := by
      have hite : ∀ y : ZMod p₂, (if G.Adj (a, 0) (a, y) then f (a, y) else 0) =
          f (a, y) - (if y = 0 then f (a, y) else 0) := fun y ↦ by
        by_cases hy : y = 0
        · subst hy; simp [G]
        · have ha : G.Adj (a, 0) (a, y) :=
            (poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2 _ _).mpr
              ⟨fun h ↦ hy (congrArg Prod.snd h).symm, Or.inr ⟨haa_sum, by simpa using hy⟩⟩
          simp only [eq_true ha, ↓reduceIte, eq_false hy, sub_zero]
      simp only [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hf_sum, hf_zero.1, sub_zero]
    have h2 : (∑ y : ZMod p₂, if G.Adj (a, 0) (a + 1, y) then f (a + 1, y) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        by_cases hy : y = 0
        · subst hy; simp [hf_zero.2]
        · have hna : ¬ G.Adj (a, 0) (a + 1, y) := fun h ↦ by
            have hr := (poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2 _ _).mp h
            rcases hr.2 with ⟨_, hy0⟩ | ⟨h1, _⟩
            · exact hy (by simpa using hy0)
            · exact (by decide : (1 : ZMod 2) ≠ 0) (ha1_sum ▸ h1)
          simp only [eq_false hna, ↓reduceIte]
    rw [h1, h2, neg_zero, hf_zero.1, hf_zero.2]; ring
  · have h1 : (∑ y : ZMod p₂, if G.Adj (a, b) (a, y) then f (a, y) else 0) =
        -f (a, b) - f (a, -b) := by
      have hne_nb : -b ≠ b := zmod_prime_neg_ne hp₂ hp2 hb
      have hite : ∀ y : ZMod p₂, (if G.Adj (a, b) (a, y) then f (a, y) else 0) =
          f (a, y) - (if y = b then f (a, y) else 0) - (if y = -b then f (a, y) else 0) :=
        fun y ↦ by
          by_cases hyb : y = b
          · subst hyb; simp [G, hne_nb.symm]
          · by_cases hyn : y = -b
            · subst hyn
              have hna : ¬ G.Adj (a, b) (a, -b) := fun h ↦ by
                have hr := (poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2 _ _).mp h
                rcases hr.2 with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact (by decide : (0 : ZMod 2) ≠ 1) (haa_sum ▸ h1)
                · exact h2 (add_neg_cancel b)
              simp only [eq_false hna, ↓reduceIte, eq_false hne_nb, sub_zero, sub_self]
            · have ha : G.Adj (a, b) (a, y) :=
                (poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2 _ _).mpr
                  ⟨fun h ↦ hyb (congrArg Prod.snd h).symm,
                    Or.inr ⟨haa_sum, fun h ↦ hyn (eq_neg_of_add_eq_zero_right h)⟩⟩
              simp only [eq_true ha, ↓reduceIte, eq_false hyb, eq_false hyn, sub_zero]
      simp only [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hf_sum, zero_sub]
    have h2 : (∑ y : ZMod p₂, if G.Adj (a, b) (a + 1, y) then f (a + 1, y) else 0) =
        f (a + 1, -b) := by
      have hite : ∀ y : ZMod p₂, (if G.Adj (a, b) (a + 1, y) then f (a + 1, y) else 0) =
          if y = -b then f (a + 1, y) else 0 := fun y ↦ by
        by_cases hy : y = -b
        · subst hy
          have ha : G.Adj (a, b) (a + 1, -b) :=
            (poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2 _ _).mpr
              ⟨fun h ↦ ha1_ne (congrArg Prod.fst h), Or.inl ⟨ha1_sum, add_neg_cancel b⟩⟩
          simp only [eq_true ha, ↓reduceIte]
        · have hna : ¬ G.Adj (a, b) (a + 1, y) := fun h ↦ by
            have hr := (poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2 _ _).mp h
            rcases hr.2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hy (eq_neg_of_add_eq_zero_right h2)
            · exact (by decide : (1 : ZMod 2) ≠ 0) (ha1_sum ▸ h1)
          simp only [eq_false hna, ↓reduceIte, eq_false hy]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2]

/-- Invariance of `restSubmodule p₂` under `(poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ`. -/
theorem restSubmodule_inv {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj]
    {f : ZMod 2 × ZMod p₂ → ℝ} (hf : f ∈ restSubmodule p₂) :
    (poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ *ᵥ f ∈ restSubmodule p₂ := by
  have hstep := fun a b ↦ mulVec_of_mem_rest hp₂ hp2 hf a b
  have hneg : ∀ a : ZMod 2, ∑ b : ZMod p₂, f (a, -b) = ∑ b : ZMod p₂, f (a, b) := fun a ↦
    Equiv.sum_comp (Equiv.neg (ZMod p₂)) (fun b ↦ f (a, b))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep 0 0, neg_zero, show (0 + 1 : ZMod 2) = 1 by decide, hf.1, hf.2.1]; ring
  · rw [hstep 1 0, neg_zero, show (1 + 1 : ZMod 2) = 0 by decide, hf.1, hf.2.1]; ring
  · simp only [hstep 0, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      show (0 + 1 : ZMod 2) = 1 by decide, hneg 0, hneg 1, hf.2.2.1, hf.2.2.2]; ring
  · simp only [hstep 1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      show (1 + 1 : ZMod 2) = 0 by decide, hneg 0, hneg 1, hf.2.2.1, hf.2.2.2]; ring

/-- `negOneSubmodule p₂` is contained in `restSubmodule p₂`, is a `(-1)`-eigenspace of the
adjacency matrix, and has dimension `p₂ - 2`. -/
theorem negOneSubmodule_props {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] :
    negOneSubmodule p₂ ≤ restSubmodule p₂ ∧
      (∀ f ∈ negOneSubmodule p₂,
        ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin f = (-1 : ℝ) • f) ∧
      Module.finrank ℝ (negOneSubmodule p₂) = p₂ - 2 := by
  have hle : negOneSubmodule p₂ ≤ restSubmodule p₂ := fun f hf ↦
    ⟨hf.1, by rw [hf.2.2 0, hf.1], hf.2.1, by simp_rw [hf.2.2]; exact hf.2.1⟩
  have hact : ∀ f ∈ negOneSubmodule p₂,
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin f = (-1 : ℝ) • f := fun f hf ↦ by
    ext ⟨a, b⟩
    change ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ *ᵥ f) (a, b) = (-1 : ℝ) * f (a, b)
    rw [mulVec_of_mem_rest hp₂ hp2 (hle hf) a b]
    rcases zmod_two_cases a with rfl | rfl
    · rw [show (0 + 1 : ZMod 2) = 1 by decide, hf.2.2 (-b)]; ring
    · rw [show (1 + 1 : ZMod 2) = 0 by decide, hf.2.2 (-b)]; ring
  let Ω := {b : ZMod p₂ // b ≠ 0}
  let sumNZ : (Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∑ b : Ω, g b
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c g ↦ by simp [← Finset.mul_sum] }
  let ext0 : (Ω → ℝ) → ZMod p₂ → ℝ := fun g b ↦ if hb : b = 0 then 0 else g ⟨b, hb⟩
  have hext0_zero : ∀ g : Ω → ℝ, ext0 g 0 = 0 := fun g ↦ by simp [ext0]
  have hext0_sum : ∀ g : Ω → ℝ, ∑ b : ZMod p₂, ext0 g b = ∑ b : Ω, g b := fun g ↦ by
    rw [← Finset.add_sum_erase _ (ext0 g) (Finset.mem_univ (0 : ZMod p₂)), hext0_zero g, zero_add]
    rw [Finset.sum_subtype (Finset.univ.erase (0 : ZMod p₂)) (p := (· ≠ (0 : ZMod p₂)))
      (fun _ ↦ by simp) (ext0 g)]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [ext0, b.2]
  let e : negOneSubmodule p₂ ≃ₗ[ℝ] LinearMap.ker sumNZ :=
    { toFun := fun f ↦ ⟨fun b ↦ f.1 (0, b.1), by
        change ∑ b : Ω, f.1 (0, b.1) = 0
        rw [← Finset.sum_subtype (Finset.univ.erase (0 : ZMod p₂)) (p := (· ≠ (0 : ZMod p₂)))
          (fun _ ↦ by simp) (fun b ↦ f.1 (0, b))]
        have hsp := Finset.add_sum_erase Finset.univ (fun b : ZMod p₂ ↦ f.1 (0, b))
          (Finset.mem_univ (0 : ZMod p₂))
        linarith [f.2.1, f.2.2.1]⟩
      invFun := fun g ↦ ⟨fun ⟨_, b⟩ ↦ ext0 g.1 b, ⟨hext0_zero g.1, by
        change ∑ b : ZMod p₂, ext0 g.1 b = 0; rw [hext0_sum]; exact g.2, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ Subtype.ext <| funext fun ⟨a, b⟩ ↦ by
        rcases zmod_two_cases a with rfl | rfl <;> by_cases hb : b = 0 <;>
          simp [ext0, hb, f.2.1, f.2.2.2]
      right_inv := fun g ↦ Subtype.ext <| funext fun ⟨b, hb⟩ ↦ by simp [ext0, hb] }
  have : Fact (1 < p₂) := ⟨by omega⟩
  have hsurj : LinearMap.range sumNZ = ⊤ := eq_top_iff.mpr fun c _ ↦
    ⟨Pi.single ⟨1, one_ne_zero⟩ c, by simp [sumNZ]⟩
  have hcard : Fintype.card Ω = p₂ - 1 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun b : ZMod p₂ ↦ b ≠ 0) =
        Finset.univ.erase 0 by ext b; simp, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have hrk := LinearMap.finrank_range_add_finrank_ker sumNZ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hcard] at hrk
  exact ⟨hle, hact, by rw [e.finrank_eq]; omega⟩

/-- Complementary decomposition `restSubmodule p₂ = negOneSubmodule p₂ ⊕ antiSubmodule p₂`. -/
theorem isCompl_negOne_anti (p₂ : ℕ) [NeZero p₂] :
    antiSubmodule p₂ ≤ restSubmodule p₂ ∧
      Disjoint (negOneSubmodule p₂) (antiSubmodule p₂) ∧
      restSubmodule p₂ ≤ negOneSubmodule p₂ ⊔ antiSubmodule p₂ := by
  refine ⟨fun f hf ↦ ⟨hf.1, by rw [hf.2.2 0, hf.1, neg_zero], hf.2.1,
      by simp_rw [hf.2.2, Finset.sum_neg_distrib, hf.2.1, neg_zero]⟩,
    Submodule.disjoint_def.mpr fun f h1 h2 ↦ funext fun ⟨a, b⟩ ↦ ?_, fun f hf ↦ ?_⟩
  · change f (a, b) = 0
    have hb0 : f (0, b) = 0 := by linarith [h1.2.2 b, h2.2.2 b]
    rcases zmod_two_cases a with rfl | rfl <;> [exact hb0; exact (h1.2.2 b).trans hb0]
  · let fp : ZMod 2 × ZMod p₂ → ℝ := fun ⟨_, b⟩ ↦ (f (0, b) + f (1, b)) / 2
    let fm : ZMod 2 × ZMod p₂ → ℝ :=
      fun ⟨a, b⟩ ↦ (if a = 0 then 1 else -1) * (f (0, b) - f (1, b)) / 2
    refine Submodule.mem_sup.mpr ⟨fp, ⟨by simp [fp, hf.1, hf.2.1], by
        change ∑ b : ZMod p₂, (f (0, b) + f (1, b)) / 2 = 0
        rw [← Finset.sum_div, Finset.sum_add_distrib, hf.2.2.1, hf.2.2.2]; norm_num, fun _ ↦ rfl⟩,
      fm, ⟨by simp [fm, hf.1, hf.2.1], by
        simp only [fm, ↓reduceIte, one_mul]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, hf.2.2.1, hf.2.2.2]; norm_num,
        fun b ↦ by simp only [fm, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]; ring⟩,
      funext fun ⟨a, b⟩ ↦ by
        rcases zmod_two_cases a with rfl | rfl <;>
          [simp [fp, fm]; simp [fp, fm, show (1 : ZMod 2) ≠ 0 by decide]] <;> ring⟩

/-- Complementary decomposition `antiSubmodule p₂ = oneSubmodule p₂ ⊕ negThreeSubmodule p₂`. -/
theorem isCompl_one_negThree (p₂ : ℕ) [NeZero p₂] :
    oneSubmodule p₂ ≤ antiSubmodule p₂ ∧
      negThreeSubmodule p₂ ≤ antiSubmodule p₂ ∧
      Disjoint (oneSubmodule p₂) (negThreeSubmodule p₂) ∧
      antiSubmodule p₂ ≤ oneSubmodule p₂ ⊔ negThreeSubmodule p₂ := by
  have h1le : oneSubmodule p₂ ≤ antiSubmodule p₂ := fun f hf ↦ by
    have hneg : ∑ b : ZMod p₂, f (0, -b) = ∑ b : ZMod p₂, f (0, b) :=
      Equiv.sum_comp (Equiv.neg (ZMod p₂)) (fun b ↦ f (0, b))
    have hsum : ∑ b : ZMod p₂, f (0, b) = 0 := by
      simp_rw [hf.2.2, Finset.sum_neg_distrib] at hneg; linarith
    exact ⟨hf.1, hsum, hf.2.1⟩
  refine ⟨h1le, fun _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩,
    Submodule.disjoint_def.mpr fun f h1 h3 ↦ funext fun ⟨a, b⟩ ↦ ?_, fun f hf ↦ ?_⟩
  · change f (a, b) = 0
    have hb0 : f (0, b) = 0 := by linarith [h1.2.2 b, h3.2.2.2 b]
    rcases zmod_two_cases a with rfl | rfl <;> [exact hb0; rw [h1.2.1 b, hb0, neg_zero]]
  · let f1 : ZMod 2 × ZMod p₂ → ℝ := fun ⟨a, b⟩ ↦ (f (a, b) - f (a, -b)) / 2
    let f3 : ZMod 2 × ZMod p₂ → ℝ := fun ⟨a, b⟩ ↦ (f (a, b) + f (a, -b)) / 2
    have hneg : ∑ b : ZMod p₂, f (0, -b) = ∑ b : ZMod p₂, f (0, b) :=
      Equiv.sum_comp (Equiv.neg (ZMod p₂)) (fun b ↦ f (0, b))
    refine Submodule.mem_sup.mpr ⟨f1, ⟨by simp [f1, hf.1],
        fun b ↦ by simp only [f1, hf.2.2]; ring, fun b ↦ by simp only [f1, neg_neg]; ring⟩,
      f3, ⟨by simp [f3, hf.1], by
        simp only [f3]; rw [← Finset.sum_div, Finset.sum_add_distrib, hneg, hf.2.1]; norm_num,
        fun b ↦ by simp only [f3, hf.2.2]; ring, fun b ↦ by simp only [f3, neg_neg]; ring⟩,
      funext fun ⟨a, b⟩ ↦ by simp [f1, f3]; ring⟩

private def posEmb (p₂ : ℕ) (i : Fin ((p₂ - 1) / 2)) : ZMod p₂ :=
  ((i.1 + 1 : ℕ) : ZMod p₂)

private lemma posEmb_props {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] :
    (∀ i, posEmb p₂ i ≠ 0) ∧ Function.Injective (posEmb p₂) ∧
      (∀ i j, posEmb p₂ i ≠ -posEmb p₂ j) ∧
      ∀ b : ZMod p₂, b ≠ 0 → ∃ i, b = posEmb p₂ i ∨ b = -posEmb p₂ i := by
  have hodd : p₂ % 2 = 1 := hp₂.eq_two_or_odd.resolve_left (by omega)
  have hne0 : ∀ i : Fin ((p₂ - 1) / 2), posEmb p₂ i ≠ 0 := fun i h ↦ by
    have hv := congrArg ZMod.val h
    rw [posEmb, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := i.isLt; omega),
      ZMod.val_zero] at hv; omega
  have hinj : Function.Injective (posEmb p₂) := fun i j h ↦ by
    have hv := congrArg ZMod.val h
    dsimp only [posEmb] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := i.isLt; omega),
      Nat.mod_eq_of_lt (by have := j.isLt; omega)] at hv
    exact Fin.ext (by omega)
  have hneneg : ∀ i j : Fin ((p₂ - 1) / 2), posEmb p₂ i ≠ -posEmb p₂ j := fun i j h ↦ by
    have h0 : (((i.1 + 1 + (j.1 + 1) : ℕ) : ZMod p₂)) = 0 := by
      rw [Nat.cast_add]; exact eq_neg_iff_add_eq_zero.mp h
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega),
      ZMod.val_zero] at hv; omega
  refine ⟨hne0, hinj, hneneg, fun b hb ↦ ?_⟩
  let S₁ := Finset.univ.image (posEmb p₂)
  let S₂ := Finset.univ.image (fun i : Fin ((p₂ - 1) / 2) ↦ -posEmb p₂ i)
  have hsub : S₁ ∪ S₂ ⊆ Finset.univ.erase (0 : ZMod p₂) := fun x hx ↦ by
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rw [Finset.mem_erase]
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact ⟨hne0 i, Finset.mem_univ _⟩
    · exact ⟨neg_ne_zero.mpr (hne0 i), Finset.mem_univ _⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨i, _, rfl⟩ := hx1; obtain ⟨j, _, hj⟩ := hx2; exact hneneg i j hj.symm
  have hcard : (Finset.univ.erase (0 : ZMod p₂)).card ≤ (S₁ ∪ S₂).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective (s := Finset.univ) (f := fun i ↦ -posEmb p₂ i)
        (neg_injective.comp hinj),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_fin, ZMod.card]
    omega
  have hmem : b ∈ S₁ ∪ S₂ :=
    (Finset.eq_of_subset_of_card_le hsub hcard).symm ▸ Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
  rcases hmem with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> [exact ⟨i, Or.inl rfl⟩; exact ⟨i, Or.inr rfl⟩]

private noncomputable def pairLift (p₂ : ℕ) (sgn2 : ℝ) :
    (Fin ((p₂ - 1) / 2) → ℝ) →ₗ[ℝ] (ZMod 2 × ZMod p₂ → ℝ) where
  toFun g x := (if x.1 = 0 then 1 else -1) *
    ∑ i : Fin ((p₂ - 1) / 2),
      if x.2 = posEmb p₂ i then g i else if x.2 = -posEmb p₂ i then sgn2 * g i else 0
  map_add' g₁ g₂ := funext fun ⟨_, _⟩ ↦ by
    dsimp only [Pi.add_apply]; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
  map_smul' c g := funext fun ⟨_, _⟩ ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring

private lemma pairLift_zero_snd {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (sgn2 : ℝ)
    (g : Fin ((p₂ - 1) / 2) → ℝ) (a : ZMod 2) : pairLift p₂ sgn2 g (a, 0) = 0 := by
  have hne0 := (posEmb_props hp₂ hp2).1
  dsimp [pairLift]
  rw [Finset.sum_eq_zero (fun i _ ↦ by
    simp only [eq_false (hne0 i).symm, eq_false (neg_ne_zero.mpr (hne0 i)).symm, ↓reduceIte]),
    mul_zero]

private lemma pairLift_neg_snd {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] {sgn2 : ℝ}
    (hs : sgn2 * sgn2 = 1) (g : Fin ((p₂ - 1) / 2) → ℝ) (b : ZMod p₂) :
    pairLift p₂ sgn2 g (0, -b) = sgn2 * pairLift p₂ sgn2 g (0, b) := by
  have hneneg := (posEmb_props hp₂ hp2).2.2.1
  dsimp [pairLift]
  rw [one_mul, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : b = posEmb p₂ i
  · have hn1 : -b ≠ posEmb p₂ i := by rw [h1]; exact (hneneg i i).symm
    have hn2 : -b = -posEmb p₂ i := by rw [h1]
    simp only [eq_true h1, eq_false hn1, eq_true hn2, ↓reduceIte]
  · by_cases h2 : b = -posEmb p₂ i
    · have hn1 : -b = posEmb p₂ i := neg_eq_iff_eq_neg.mpr h2
      simp only [eq_false h1, eq_true h2, eq_true hn1, ↓reduceIte, ← mul_assoc, hs, one_mul]
    · have hn1 : -b ≠ posEmb p₂ i := fun h ↦ h2 (neg_eq_iff_eq_neg.mp h)
      have hn2 : -b ≠ -posEmb p₂ i := fun h ↦ h1 (neg_inj.mp h)
      simp only [eq_false h1, eq_false h2, eq_false hn1, eq_false hn2, ↓reduceIte, mul_zero]

private lemma pairLift_eval_pos {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (sgn2 : ℝ)
    (g : Fin ((p₂ - 1) / 2) → ℝ) (j : Fin ((p₂ - 1) / 2)) :
    pairLift p₂ sgn2 g (0, posEmb p₂ j) = g j := by
  obtain ⟨_, hinj, hneneg, _⟩ := posEmb_props hp₂ hp2
  dsimp [pairLift]
  rw [one_mul, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : posEmb p₂ j ≠ posEmb p₂ i := fun h ↦ hij (hinj h.symm)
    simp only [eq_false hne, eq_false (hneneg j i), ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- `oneSubmodule p₂` is a `1`-eigenspace of dimension `(p₂ - 1) / 2`, and `negThreeSubmodule p₂`
is a `(-3)`-eigenspace of dimension `(p₂ - 3) / 2`. -/
theorem one_and_negThree_props {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] :
    (∀ f ∈ oneSubmodule p₂,
        ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin f = (1 : ℝ) • f) ∧
      Module.finrank ℝ (oneSubmodule p₂) = (p₂ - 1) / 2 ∧
      (∀ f ∈ negThreeSubmodule p₂,
        ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin f = (-3 : ℝ) • f) ∧
      Module.finrank ℝ (negThreeSubmodule p₂) = (p₂ - 3) / 2 := by
  have hodd : p₂ % 2 = 1 := hp₂.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨h1le, h3le, _, _⟩ := isCompl_one_negThree p₂
  have hrle := (isCompl_negOne_anti p₂).1
  have hact1 : ∀ f ∈ oneSubmodule p₂,
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin f = (1 : ℝ) • f := fun f hf ↦ by
    ext ⟨a, b⟩
    change ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ *ᵥ f) (a, b) = (1 : ℝ) * f (a, b)
    rw [mulVec_of_mem_rest hp₂ hp2 (hrle (h1le hf)) a b]
    rcases zmod_two_cases a with rfl | rfl
    · rw [show (0 + 1 : ZMod 2) = 1 by decide, hf.2.1 (-b), hf.2.2 b]; ring
    · rw [show (1 + 1 : ZMod 2) = 0 by decide, hf.2.1 b, hf.2.1 (-b), hf.2.2 b]; ring
  have hact3 : ∀ f ∈ negThreeSubmodule p₂,
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).mulVecLin f = (-3 : ℝ) • f := fun f hf ↦ by
    ext ⟨a, b⟩
    change ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ *ᵥ f) (a, b) = (-3 : ℝ) * f (a, b)
    rw [mulVec_of_mem_rest hp₂ hp2 (hrle (h3le hf)) a b]
    rcases zmod_two_cases a with rfl | rfl
    · rw [show (0 + 1 : ZMod 2) = 1 by decide, hf.2.2.1 (-b), hf.2.2.2 b]; ring
    · rw [show (1 + 1 : ZMod 2) = 0 by decide, hf.2.2.1 b, hf.2.2.1 (-b), hf.2.2.2 b]; ring
  have hpair_one : ∀ (sgn2 : ℝ) (g : Fin ((p₂ - 1) / 2) → ℝ) (b : ZMod p₂),
      pairLift p₂ sgn2 g (1, b) = -pairLift p₂ sgn2 g (0, b) := fun sgn2 g b ↦ by
    dsimp [pairLift]; ring
  have hsymm_eq : ∀ {sgn2 : ℝ}, sgn2 * sgn2 = 1 → ∀ {f : ZMod 2 × ZMod p₂ → ℝ},
      f (0, 0) = 0 → (∀ b, f (1, b) = -f (0, b)) → (∀ b, f (0, -b) = sgn2 * f (0, b)) →
      f = pairLift p₂ sgn2 (fun i ↦ f (0, posEmb p₂ i)) := by
    intro sgn2 hs f hf0 hf1 hfs
    ext ⟨a, b⟩
    have h0 : ∀ y : ZMod p₂,
        f (0, y) = pairLift p₂ sgn2 (fun i ↦ f (0, posEmb p₂ i)) (0, y) := fun y ↦ by
      by_cases hy : y = 0
      · subst hy; rw [hf0, pairLift_zero_snd hp₂ hp2]
      · obtain ⟨i, rfl | rfl⟩ := (posEmb_props hp₂ hp2).2.2.2 y hy
        · rw [pairLift_eval_pos hp₂ hp2]
        · rw [hfs (posEmb p₂ i), pairLift_neg_snd hp₂ hp2 hs, pairLift_eval_pos hp₂ hp2]
    rcases zmod_two_cases a with rfl | rfl
    · exact h0 b
    · rw [hf1 b, hpair_one, h0 b]
  let e1 : (Fin ((p₂ - 1) / 2) → ℝ) ≃ₗ[ℝ] oneSubmodule p₂ :=
    { toFun := fun g ↦ ⟨pairLift p₂ (-1) g,
        ⟨pairLift_zero_snd hp₂ hp2 (-1) g 0, hpair_one (-1) g,
          fun b ↦ by simpa using pairLift_neg_snd hp₂ hp2 (sgn2 := -1) (by norm_num) g b⟩⟩
      invFun := fun f i ↦ f.1 (0, posEmb p₂ i)
      map_add' := fun _ _ ↦ Subtype.ext ((pairLift p₂ (-1)).map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext ((pairLift p₂ (-1)).map_smul _ _)
      left_inv := fun g ↦ funext fun i ↦ pairLift_eval_pos hp₂ hp2 (-1) g i
      right_inv := fun f ↦ Subtype.ext
        (hsymm_eq (sgn2 := -1) (by norm_num) f.2.1 f.2.2.1
          (fun b ↦ by simpa using f.2.2.2 b)).symm }
  let sumM : (Fin ((p₂ - 1) / 2) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ 2 * ∑ i : Fin ((p₂ - 1) / 2), g i
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c g ↦ by simp [← Finset.mul_sum]; ring }
  have hsum_pair : ∀ g : Fin ((p₂ - 1) / 2) → ℝ,
      ∑ b : ZMod p₂, pairLift p₂ 1 g (0, b) = sumM g := fun g ↦ by
    have hneneg := (posEmb_props hp₂ hp2).2.2.1
    dsimp [pairLift]; simp only [one_mul]
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin ((p₂ - 1) / 2),
        (∑ b : ZMod p₂,
          if b = posEmb p₂ i then g i else if b = -posEmb p₂ i then g i else 0) =
          2 * g i := fun i ↦ by
      have hsp : ∀ b : ZMod p₂,
          (if b = posEmb p₂ i then g i else if b = -posEmb p₂ i then g i else 0) =
            (if b = posEmb p₂ i then g i else 0) + (if b = -posEmb p₂ i then g i else 0) :=
        fun b ↦ by
          by_cases h1 : b = posEmb p₂ i
          · have h2 : b ≠ -posEmb p₂ i := by rw [h1]; exact hneneg i i
            simp only [eq_true h1, eq_false h2, ↓reduceIte, add_zero]
          · simp only [eq_false h1, ↓reduceIte, zero_add]
      simp only [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hi, ← Finset.mul_sum]; rfl
  let e3 : negThreeSubmodule p₂ ≃ₗ[ℝ] LinearMap.ker sumM :=
    { toFun := fun f ↦ ⟨fun i ↦ f.1 (0, posEmb p₂ i), by
        have heq := hsymm_eq (sgn2 := 1) (by norm_num) f.2.1 f.2.2.2.1
          (fun b ↦ by simpa using f.2.2.2.2 b)
        change sumM (fun i ↦ f.1 (0, posEmb p₂ i)) = 0; rw [← hsum_pair, ← heq]; exact f.2.2.1⟩
      invFun := fun g ↦ ⟨pairLift p₂ 1 g.1,
        ⟨pairLift_zero_snd hp₂ hp2 1 g.1 0, by rw [hsum_pair]; exact g.2,
          hpair_one 1 g.1, fun b ↦ by
            simpa using pairLift_neg_snd hp₂ hp2 (sgn2 := 1) (by norm_num) g.1 b⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ Subtype.ext
        (hsymm_eq (sgn2 := 1) (by norm_num) f.2.1 f.2.2.2.1
          (fun b ↦ by simpa using f.2.2.2.2 b)).symm
      right_inv := fun g ↦ Subtype.ext (funext fun i ↦ pairLift_eval_pos hp₂ hp2 1 g.1 i) }
  have hm_pos : 0 < (p₂ - 1) / 2 := by omega
  have hsurj : LinearMap.range sumM = ⊤ := eq_top_iff.mpr fun c _ ↦
    ⟨Pi.single ⟨0, hm_pos⟩ (c / 2), by simp [sumM]; ring⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker sumM
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrk
  exact ⟨hact1, by rw [← e1.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin],
    hact3, by rw [e3.finrank_eq]; omega⟩

end InvariantSubspaces

end Papers.arxiv_2603_19669
