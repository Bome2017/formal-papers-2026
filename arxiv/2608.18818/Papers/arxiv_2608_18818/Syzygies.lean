module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2608_18818.Covering
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.Basic

/-!
# Low-Degree Syzygies, Two-Syzygy Classification, and the Packet-Free Half-Way Bound

This module develops the algebraic syzygy analysis and conditional second-moment covering bound for
the function-field Lonely Runner problem under standard Lean axioms:

1. **Low-degree relation spaces and triple kernel intersections**: `syzygyEvalLinearMap`,
   `relationSpace`, the block-sum rank-nullity identity `finrank_sup_circulantBlock` (with
   `finrank_sup_circulantBlock_add_finrank_relationSpace` and
   `two_mul_le_add_finrank_relationSpace`), and the exact triple-kernel intersection formulas
   `finrank_inf_circulantKernel`, `card_inf_circulantKernel`, and `card_inf_circulantKernel_real`.
2. **Classification of triples with two independent syzygies**: `two_syzygy_classification` (over
   arbitrary fields $F$ and all $k \in \mathbb{N}$ via $\mathbb{Z} \cup \{-\infty\}$ degree),
   `two_syzygy_classification_natDegree` for $k \ge 2$, and explicit $k = 3$ sharpness examples over
   $\mathbb{F}_2$ (`exists_low_degree_syzygy_typeOneExample`,
   `not_exists_common_factor_packet_typeOneExample`, `exists_common_factor_packet_typeTwoExample`,
   `not_exists_low_degree_syzygy_typeTwoExample`).
3. **Packet-free covering sequences and the half-way bound**: `harmfulPairs`,
   `IsPacketFreeSequence`, `PrimePowField`, `IsPrimePowPacketFreeSequence`, the half-way lower
   bounds `packet_free_halfway`, `packet_free_halfway_eventually_of_pos`,
   `primePow_packet_free_halfway`, and `primePow_packet_free_halfway_eventually_of_pos`, and the
   satisfiability witnesses `isPacketFreeSequence_standardMonicFamily_one` and
   `isPrimePowPacketFreeSequence_standardMonicFamily_one`.

## Main declarations

- `Papers.arxiv_2608_18818.syzygyEvalLinearMap`, `Papers.arxiv_2608_18818.relationSpace`,
  `Papers.arxiv_2608_18818.finrank_sup_circulantBlock`,
  `Papers.arxiv_2608_18818.finrank_inf_circulantKernel`,
  `Papers.arxiv_2608_18818.card_inf_circulantKernel`,
  `Papers.arxiv_2608_18818.card_inf_circulantKernel_real`
- `Papers.arxiv_2608_18818.two_syzygy_classification`,
  `Papers.arxiv_2608_18818.two_syzygy_classification_natDegree`,
  `Papers.arxiv_2608_18818.not_exists_common_factor_packet_typeOneExample`,
  `Papers.arxiv_2608_18818.not_exists_low_degree_syzygy_typeTwoExample`
- `Papers.arxiv_2608_18818.harmfulPairs`, `Papers.arxiv_2608_18818.IsPacketFreeSequence`,
  `Papers.arxiv_2608_18818.PrimePowField`,
  `Papers.arxiv_2608_18818.IsPrimePowPacketFreeSequence`,
  `Papers.arxiv_2608_18818.packet_free_halfway`,
  `Papers.arxiv_2608_18818.primePow_packet_free_halfway`,
  `Papers.arxiv_2608_18818.isPrimePowPacketFreeSequence_standardMonicFamily_one`

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

- Section 1.3 and Section 7.2:
  `relationSpace`, `two_syzygy_classification`, `two_syzygy_classification_natDegree`, and the
  $k = 3$ Type-(i) / Type-(ii) sharpness examples over $\mathbb{F}_2$.
- Section 7.1:
  `syzygyEvalLinearMap`, `relationSpace`, `finrank_sup_circulantBlock_add_finrank_relationSpace`,
  `finrank_sup_circulantBlock`, `finrank_inf_circulantKernel`, `card_inf_circulantKernel`,
  `card_inf_circulantKernel_real`.
- Section 7.3:
  `harmfulPairs`, `IsPacketFreeSequence`, `IsPrimePowPacketFreeSequence`, `packet_free_halfway`,
  `packet_free_halfway_eventually_of_pos`, `primePow_packet_free_halfway`,
  `primePow_packet_free_halfway_eventually_of_pos`, `isPacketFreeSequence_standardMonicFamily_one`,
  `isPrimePowPacketFreeSequence_standardMonicFamily_one`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

open scoped Papers.arxiv_2608_18818

/-! ### Section 7.1: Low-degree relation spaces and triple kernel intersections -/

section RelationSpace

/-- `Fintype` instance on submodules of `Polynomial.degreeLT F M` over a finite field $F$. -/
noncomputable scoped instance (priority := low) instFintypeSubmoduleDegreeLT
    {F : Type*} [Field F] [Fintype F] {M : ℕ} (U : Submodule F (Polynomial.degreeLT F M)) :
    Fintype U := Fintype.ofFinite U

variable (F : Type*) [Field F]

/-- Linear combination map $A_k^3 \to F[T]$ sending $(A, B, C) \mapsto A m + B f + C g$, where
$A_k = F[T]_{< k}$. -/
noncomputable def syzygyEvalLinearMap (k : ℕ) (m f g : F[X]) :
    (Polynomial.degreeLT F k × Polynomial.degreeLT F k × Polynomial.degreeLT F k) →ₗ[F] F[X] where
  toFun u := u.1.1 * m + u.2.1.1 * f + u.2.2.1 * g
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Polynomial.smul_eq_C_mul,
      RingHom.id_apply]; ring
lemma syzygyEvalLinearMap_def (k : ℕ) (m f g : F[X])
    (u : Polynomial.degreeLT F k × Polynomial.degreeLT F k × Polynomial.degreeLT F k) :
    syzygyEvalLinearMap F k m f g u = u.1.1 * m + u.2.1.1 * f + u.2.2.1 * g := by rfl
@[simp, grind =] theorem syzygyEvalLinearMap_apply (k : ℕ) (m f g : F[X])
    (u : Polynomial.degreeLT F k × Polynomial.degreeLT F k × Polynomial.degreeLT F k) :
    syzygyEvalLinearMap F k m f g u = u.1.1 * m + u.2.1.1 * f + u.2.2.1 * g := by rfl
/-- Explicit triple evaluation $(A, B, C) \mapsto A m + B f + C g$ for `syzygyEvalLinearMap`. -/
theorem syzygyEvalLinearMap_mk (k : ℕ) (m f g : F[X]) (A B C : Polynomial.degreeLT F k) :
    syzygyEvalLinearMap F k m f g (A, B, C) = A.1 * m + B.1 * f + C.1 * g := by rfl
/-- Low-degree syzygy space $\mathcal{R}_k(m, f, g) = \{(A, B, C) \in A_k^3 : A m + B f + C g = 0\}$
of three polynomials $m, f, g \in F[T]$. -/
noncomputable def relationSpace (k : ℕ) (m f g : F[X]) :
    Submodule F (Polynomial.degreeLT F k × Polynomial.degreeLT F k × Polynomial.degreeLT F k) :=
  LinearMap.ker (syzygyEvalLinearMap F k m f g)
lemma relationSpace_def (k : ℕ) (m f g : F[X]) :
    relationSpace F k m f g = LinearMap.ker (syzygyEvalLinearMap F k m f g) := by rfl
@[simp, grind =] theorem mem_relationSpace_iff {k : ℕ} {m f g : F[X]}
    {u : Polynomial.degreeLT F k × Polynomial.degreeLT F k × Polynomial.degreeLT F k} :
    u ∈ relationSpace F k m f g ↔ u.1.1 * m + u.2.1.1 * f + u.2.2.1 * g = 0 := by rfl
/-- Membership criterion for an explicit triple $(A, B, C) \in \mathcal{R}_k(m, f, g)$. -/
theorem mk_mem_relationSpace_iff {k : ℕ} {m f g : F[X]} {A B C : Polynomial.degreeLT F k} :
    (A, B, C) ∈ relationSpace F k m f g ↔ A.1 * m + B.1 * f + C.1 * g = 0 := by rfl
private lemma finrank_triple_degreeLT (k : ℕ) :
    Module.finrank F
      (Polynomial.degreeLT F k × Polynomial.degreeLT F k × Polynomial.degreeLT F k) = 3 * k := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_degreeLT]; omega
/-- Dimension bound $\dim_F \mathcal{R}_k(m, f, g) \le 3 k$. -/
theorem finrank_relationSpace_le (k : ℕ) (m f g : F[X]) :
    Module.finrank F (relationSpace F k m f g) ≤ 3 * k :=
  (Submodule.finrank_le (relationSpace F k m f g)).trans_eq (finrank_triple_degreeLT F k)
@[simp, grind =] theorem relationSpace_zero (m f g : F[X]) :
    relationSpace F 0 m f g = ⊥ := by
  ext ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  obtain rfl : a = 0 := by simpa [Polynomial.mem_degreeLT] using ha
  obtain rfl : b = 0 := by simpa [Polynomial.mem_degreeLT] using hb
  obtain rfl : c = 0 := by simpa [Polynomial.mem_degreeLT] using hc
  simp
/-- Vanishing $\dim_F \mathcal{R}_0(m, f, g) = 0$ at $k = 0$. -/
theorem finrank_relationSpace_zero (m f g : F[X]) :
    Module.finrank F (relationSpace F 0 m f g) = 0 := by rw [relationSpace_zero, finrank_bot]
/-- Linear isomorphism $\mathcal{R}_k(m, f, g) \simeq_F \mathcal{R}_k(m, g, f)$ induced by swapping
the second and third syzygy coordinates. -/
noncomputable def relationSpaceSwapEquiv (k : ℕ) (m f g : F[X]) :
    relationSpace F k m f g ≃ₗ[F] relationSpace F k m g f where
  toFun u := ⟨(u.1.1, u.1.2.2, u.1.2.1), by
    have hu := (mem_relationSpace_iff F).mp u.2
    rw [mem_relationSpace_iff]; dsimp only; linear_combination hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨(u.1.1, u.1.2.2, u.1.2.1), by
    have hu := (mem_relationSpace_iff F).mp u.2
    rw [mem_relationSpace_iff]; dsimp only; linear_combination hu⟩
  left_inv u := by ext <;> rfl
  right_inv u := by ext <;> rfl
/-- Symmetry $\dim_F \mathcal{R}_k(m, f, g) = \dim_F \mathcal{R}_k(m, g, f)$ in the last two
arguments. -/
theorem finrank_relationSpace_comm (k : ℕ) (m f g : F[X]) :
    Module.finrank F (relationSpace F k m f g) = Module.finrank F (relationSpace F k m g f) :=
  LinearEquiv.finrank_eq (relationSpaceSwapEquiv F k m f g)
private noncomputable def syzygyBoundedEvalMap {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) :
    (Polynomial.degreeLT F k × Polynomial.degreeLT F k × Polynomial.degreeLT F k) →ₗ[F]
      Polynomial.degreeLT F (D + k) where
  toFun u := ⟨u.1.1 * m + u.2.1.1 * f + u.2.2.1 * g, Submodule.add_mem _ (Submodule.add_mem _
    (mul_comm u.1.1 m ▸ mul_mem_degreeLT_of_natDegree_le F hm u.1.2)
    (mul_comm u.2.1.1 f ▸ mul_mem_degreeLT_of_natDegree_le F hf u.2.1.2))
    (mul_comm u.2.2.1 g ▸ mul_mem_degreeLT_of_natDegree_le F hg u.2.2.2)⟩
  map_add' u v := Subtype.ext (by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring)
  map_smul' c u := Subtype.ext (by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Polynomial.smul_eq_C_mul,
      RingHom.id_apply]; ring)
private lemma ker_syzygyBoundedEvalMap {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) :
    LinearMap.ker (syzygyBoundedEvalMap F (k := k) hm hf hg) = relationSpace F k m f g := by
  ext u; rw [LinearMap.mem_ker, Subtype.ext_iff, mem_relationSpace_iff]; rfl
private lemma range_syzygyBoundedEvalMap {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) :
    LinearMap.range (syzygyBoundedEvalMap F (k := k) hm hf hg) =
      circulantBlock F D k m ⊔ circulantBlock F D k f ⊔ circulantBlock F D k g := by
  ext p; rw [LinearMap.mem_range]; refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    have h1 : (⟨u.1.1 * m, mul_comm u.1.1 m ▸ mul_mem_degreeLT_of_natDegree_le F hm u.1.2⟩ :
        Polynomial.degreeLT F (D + k)) ∈ circulantBlock F D k m :=
      (mem_circulantBlock_iff F).mpr ⟨u.1.1, u.1.2, mul_comm _ _⟩
    have h2 : (⟨u.2.1.1 * f, mul_comm u.2.1.1 f ▸ mul_mem_degreeLT_of_natDegree_le F hf u.2.1.2⟩ :
        Polynomial.degreeLT F (D + k)) ∈ circulantBlock F D k f :=
      (mem_circulantBlock_iff F).mpr ⟨u.2.1.1, u.2.1.2, mul_comm _ _⟩
    have h3 : (⟨u.2.2.1 * g, mul_comm u.2.2.1 g ▸ mul_mem_degreeLT_of_natDegree_le F hg u.2.2.2⟩ :
        Polynomial.degreeLT F (D + k)) ∈ circulantBlock F D k g :=
      (mem_circulantBlock_iff F).mpr ⟨u.2.2.1, u.2.2.2, mul_comm _ _⟩
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left h1))
      (Submodule.mem_sup_left (Submodule.mem_sup_right h2))) (Submodule.mem_sup_right h3)
  · rcases Submodule.mem_sup.mp hp with ⟨p₁₂, hp₁₂, p₃, hp₃, rfl⟩
    rcases Submodule.mem_sup.mp hp₁₂ with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    obtain ⟨a, ha, ha_eq⟩ := (mem_circulantBlock_iff F).mp hp₁
    obtain ⟨b, hb, hb_eq⟩ := (mem_circulantBlock_iff F).mp hp₂
    obtain ⟨c, hc, hc_eq⟩ := (mem_circulantBlock_iff F).mp hp₃
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), Subtype.ext ?_⟩
    change a * m + b * f + c * g = p₁.1 + p₂.1 + p₃.1; rw [ha_eq, hb_eq, hc_eq]; ring
/-- Additive rank-nullity identity $\dim_F(U_m + U_f + U_g) + \dim_F \mathcal{R}_k(m, f, g) = 3 k$
whenever $\deg m, \deg f, \deg g \le D$. -/
theorem finrank_sup_circulantBlock_add_finrank_relationSpace {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) :
    Module.finrank F ↥(circulantBlock F D k m ⊔ circulantBlock F D k f ⊔ circulantBlock F D k g) +
      Module.finrank F (relationSpace F k m f g) = 3 * k := by
  rw [← range_syzygyBoundedEvalMap F (k := k) hm hf hg,
    ← ker_syzygyBoundedEvalMap F (k := k) hm hf hg,
    LinearMap.finrank_range_add_finrank_ker, finrank_triple_degreeLT]
/-- Dimension formula $\dim_F(U_m + U_f + U_g) = 3 k - \dim_F \mathcal{R}_k(m, f, g)$ whenever
$\deg m, \deg f, \deg g \le D$. -/
theorem finrank_sup_circulantBlock {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) :
    Module.finrank F ↥(circulantBlock F D k m ⊔ circulantBlock F D k f ⊔ circulantBlock F D k g) =
      3 * k - Module.finrank F (relationSpace F k m f g) := by
  have h := finrank_sup_circulantBlock_add_finrank_relationSpace F (k := k) hm hf hg; omega
/-- Lower bound $2 k \le D + \dim_F \mathcal{R}_k(m, f, g)$ whenever $\deg m, \deg f, \deg g \le D$,
reflecting $U_m + U_f + U_g \subseteq V_{D+k}$. -/
theorem two_mul_le_add_finrank_relationSpace {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) :
    2 * k ≤ D + Module.finrank F (relationSpace F k m f g) := by
  have hsum := finrank_sup_circulantBlock_add_finrank_relationSpace F (k := k) hm hf hg
  have hle := (Submodule.finrank_le
    (circulantBlock F D k m ⊔ circulantBlock F D k f ⊔ circulantBlock F D k g)).trans_eq
    (finrank_degreeLT F (D + k))
  omega
private lemma inf_circulantKernel_eq_perpSubspace_sup (D k : ℕ) (m f g : F[X]) :
    circulantKernel F D k m ⊓ circulantKernel F D k f ⊓ circulantKernel F D k g =
      perpSubspace (circulantBlock F D k m ⊔ circulantBlock F D k f ⊔ circulantBlock F D k g) := by
  rw [circulantKernel_def, circulantKernel_def, circulantKernel_def, ← perpSubspace_sup,
    ← perpSubspace_sup]
/-- Dimension formula $\dim_F(K_m \cap K_f \cap K_g) = D + \dim_F \mathcal{R}_k(m, f, g) - 2 k$
whenever $\deg m, \deg f, \deg g \le D$. -/
theorem finrank_inf_circulantKernel {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D) :
    Module.finrank F
      ↥(circulantKernel F D k m ⊓ circulantKernel F D k f ⊓ circulantKernel F D k g) =
      D + Module.finrank F (relationSpace F k m f g) - 2 * k := by
  rw [inf_circulantKernel_eq_perpSubspace_sup, finrank_perpSubspace]
  have hsum := finrank_sup_circulantBlock_add_finrank_relationSpace F (k := k) hm hf hg
  have hle := (Submodule.finrank_le
    (circulantBlock F D k m ⊔ circulantBlock F D k f ⊔ circulantBlock F D k g)).trans_eq
    (finrank_degreeLT F (D + k))
  omega
/-- Exact triple-kernel intersection cardinality $|K_m \cap K_f \cap K_g| =
q^{D + \dim_F \mathcal{R}_k(m, f, g) - 2 k}$ over a finite field $F$ whenever
$\deg m, \deg f, \deg g \le D$. -/
theorem card_inf_circulantKernel [Fintype F] {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    [Fintype ↥(circulantKernel F D k m ⊓ circulantKernel F D k f ⊓ circulantKernel F D k g)] :
    Fintype.card ↥(circulantKernel F D k m ⊓ circulantKernel F D k f ⊓ circulantKernel F D k g) =
      Fintype.card F ^ (D + Module.finrank F (relationSpace F k m f g) - 2 * k) := by
  rw [Module.card_eq_pow_finrank (K := F), finrank_inf_circulantKernel F hm hf hg]
/-- Real integer-power triple-kernel intersection formula
$|K_m \cap K_f \cap K_g| = q^{D - 2 k + \dim_F \mathcal{R}_k(m, f, g)}$ over a finite field $F$
whenever $\deg m, \deg f, \deg g \le D$. -/
theorem card_inf_circulantKernel_real [Fintype F] {D k : ℕ} {m f g : F[X]}
    (hm : m.natDegree ≤ D) (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    [Fintype ↥(circulantKernel F D k m ⊓ circulantKernel F D k f ⊓ circulantKernel F D k g)] :
    (Fintype.card
      ↥(circulantKernel F D k m ⊓ circulantKernel F D k f ⊓ circulantKernel F D k g) : ℝ) =
      (Fintype.card F : ℝ) ^
        ((D : ℤ) - 2 * (k : ℤ) + (Module.finrank F (relationSpace F k m f g) : ℤ)) := by
  have hle := two_mul_le_add_finrank_relationSpace F (k := k) hm hf hg
  rw [card_inf_circulantKernel F hm hf hg, Nat.cast_pow, ← zpow_natCast]; congr 1; omega

end RelationSpace

/-! ### Section 7.2: Two-syzygy classification and sharpness over $\mathbb{F}_2$ -/

section TwoSyzygyClassification

/-- Characterization of the $\mathbb{Z} \cup \{-\infty\}$ degree bound $\deg p \le d$ for
$p \in R[T]$ and $d \in \mathbb{Z}$. -/
theorem map_degree_le_int_iff {R : Type*} [Semiring R] {p : R[X]} {d : ℤ} :
    WithBot.map (Nat.cast : ℕ → ℤ) p.degree ≤ (d : WithBot ℤ) ↔
      p = 0 ∨ (p.natDegree : ℤ) ≤ d := by
  rcases eq_or_ne p 0 with rfl | hp <;> [simp; (rw [Polynomial.degree_eq_natDegree hp]; simp [hp])]
private lemma exists_coprime_triple_factor {F : Type*} [Field F] {X Y Z : F[X]}
    (hne : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) :
    ∃ d X₀ Y₀ Z₀ α β γ : F[X],
      d ≠ 0 ∧ X = d * X₀ ∧ Y = d * Y₀ ∧ Z = d * Z₀ ∧ α * X₀ + β * Y₀ + γ * Z₀ = 1 := by
  classical
  let d₁₂ := EuclideanDomain.gcd X Y
  let d := EuclideanDomain.gcd d₁₂ Z
  have hd : d ≠ 0 := fun h0 ↦ by
    change EuclideanDomain.gcd (EuclideanDomain.gcd X Y) Z = 0 at h0
    rw [EuclideanDomain.gcd_eq_zero_iff, EuclideanDomain.gcd_eq_zero_iff] at h0
    rcases hne with hX | hY | hZ <;> [exact hX h0.1.1; exact hY h0.1.2; exact hZ h0.2]
  obtain ⟨X₀, hX⟩ := dvd_trans (EuclideanDomain.gcd_dvd_left d₁₂ Z)
    (EuclideanDomain.gcd_dvd_left X Y)
  obtain ⟨Y₀, hY⟩ := dvd_trans (EuclideanDomain.gcd_dvd_left d₁₂ Z)
    (EuclideanDomain.gcd_dvd_right X Y)
  obtain ⟨Z₀, hZ⟩ := EuclideanDomain.gcd_dvd_right d₁₂ Z
  refine ⟨d, X₀, Y₀, Z₀, EuclideanDomain.gcdA X Y * EuclideanDomain.gcdA d₁₂ Z,
    EuclideanDomain.gcdB X Y * EuclideanDomain.gcdA d₁₂ Z, EuclideanDomain.gcdB d₁₂ Z,
    hd, hX, hY, hZ, mul_left_cancel₀ hd ?_⟩
  calc d * (EuclideanDomain.gcdA X Y * EuclideanDomain.gcdA d₁₂ Z * X₀ +
        EuclideanDomain.gcdB X Y * EuclideanDomain.gcdA d₁₂ Z * Y₀ +
        EuclideanDomain.gcdB d₁₂ Z * Z₀)
      = (d * X₀ * EuclideanDomain.gcdA X Y + d * Y₀ * EuclideanDomain.gcdB X Y) *
          EuclideanDomain.gcdA d₁₂ Z + d * Z₀ * EuclideanDomain.gcdB d₁₂ Z := by ring
    _ = d := by rw [← hX, ← hY, ← hZ, ← EuclideanDomain.gcd_eq_gcd_ab X Y,
        ← EuclideanDomain.gcd_eq_gcd_ab d₁₂ Z]
    _ = d * 1 := (mul_one d).symm
private lemma map_degree_le_sub_two_of_mul_mem_degreeLT {F : Type*} [Field F] {k : ℕ}
    {s p : F[X]} (hs0 : s ≠ 0) (hs1 : 1 ≤ s.natDegree) (hmul : s * p ∈ Polynomial.degreeLT F k) :
    WithBot.map (Nat.cast : ℕ → ℤ) p.degree ≤ (((k : ℤ) - 2 : ℤ) : WithBot ℤ) := by
  rw [map_degree_le_int_iff]
  rcases eq_or_ne p 0 with rfl | hp; · exact Or.inl rfl
  have hlt := (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hs0 hp)).mpr
    (Polynomial.mem_degreeLT.mp hmul)
  rw [Polynomial.natDegree_mul hs0 hp] at hlt; exact Or.inr (by omega)
private lemma map_degree_det_le_two_mul_sub_two {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k)
    {p₁ q₁ p₂ q₂ : F[X]} (hp₁ : p₁ ∈ Polynomial.degreeLT F k) (hq₁ : q₁ ∈ Polynomial.degreeLT F k)
    (hp₂ : p₂ ∈ Polynomial.degreeLT F k) (hq₂ : q₂ ∈ Polynomial.degreeLT F k) :
    WithBot.map (Nat.cast : ℕ → ℤ) (p₁ * q₂ - q₁ * p₂).degree ≤
      (((2 * (k : ℤ) - 2 : ℤ)) : WithBot ℤ) := by
  have hprod : ∀ {a b : F[X]}, a ∈ Polynomial.degreeLT F k → b ∈ Polynomial.degreeLT F k →
      ((a * b).natDegree : ℤ) ≤ 2 * (k : ℤ) - 2 := fun {a b} ha hb ↦ by
    rcases eq_or_ne a 0 with rfl | ha0; · simp; omega
    rcases eq_or_ne b 0 with rfl | hb0; · simp; omega
    have hak := (Polynomial.natDegree_lt_iff_degree_lt ha0).mpr (Polynomial.mem_degreeLT.mp ha)
    have hbk := (Polynomial.natDegree_lt_iff_degree_lt hb0).mpr (Polynomial.mem_degreeLT.mp hb)
    rw [Polynomial.natDegree_mul ha0 hb0]; omega
  rw [map_degree_le_int_iff]; right
  have hsub : ((p₁ * q₂ - q₁ * p₂).natDegree : ℤ) ≤
      max ((p₁ * q₂).natDegree : ℤ) ((q₁ * p₂).natDegree : ℤ) :=
    mod_cast Polynomial.natDegree_sub_le (p₁ * q₂) (q₁ * p₂)
  exact hsub.trans (max_le (hprod hp₁ hq₂) (hprod hq₁ hp₂))
private lemma map_degree_le_of_mul_eq {F : Type*} [Field F] {d p w : F[X]} {B : ℤ}
    (hd : d ≠ 0) (hw : w = d * p)
    (hdeg : WithBot.map (Nat.cast : ℕ → ℤ) w.degree ≤ (B : WithBot ℤ)) :
    WithBot.map (Nat.cast : ℕ → ℤ) p.degree ≤ (B : WithBot ℤ) := by
  rw [map_degree_le_int_iff] at hdeg ⊢
  rcases eq_or_ne p 0 with rfl | hp; · exact Or.inl rfl
  rcases hdeg with h0 | hle; · exact absurd (hw ▸ h0) (mul_ne_zero hd hp)
  have hnat : p.natDegree ≤ w.natDegree := by rw [hw, Polynomial.natDegree_mul hd hp]; omega
  exact Or.inr (by omega)
private lemma two_syzygy_of_indep_relations {F : Type*} [Field F] {k : ℕ} (hk1 : 1 ≤ k)
    {m f g : F[X]} (hmfg0 : ¬ (m = 0 ∧ f = 0 ∧ g = 0)) {A₁ B₁ C₁ A₂ B₂ C₂ : F[X]}
    (hA₁_m : A₁ ∈ Polynomial.degreeLT F k) (hB₁_m : B₁ ∈ Polynomial.degreeLT F k)
    (hC₁_m : C₁ ∈ Polynomial.degreeLT F k) (hA₂_m : A₂ ∈ Polynomial.degreeLT F k)
    (hB₂_m : B₂ ∈ Polynomial.degreeLT F k) (hC₂_m : C₂ ∈ Polynomial.degreeLT F k)
    (hrel₁ : A₁ * m + B₁ * f + C₁ * g = 0) (hrel₂ : A₂ * m + B₂ * f + C₂ * g = 0)
    (hind : ∀ c₁ c₂ : F, Polynomial.C c₁ * A₁ + Polynomial.C c₂ * A₂ = 0 →
      Polynomial.C c₁ * B₁ + Polynomial.C c₂ * B₂ = 0 →
      Polynomial.C c₁ * C₁ + Polynomial.C c₂ * C₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    (∃ A B C : F[X], (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) A.degree ≤ (((k : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) B.degree ≤ (((k : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) C.degree ≤ (((k : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
      A * m + B * f + C * g = 0) ∨
    (∃ P m₀ f₀ g₀ : F[X], P ≠ 0 ∧
      WithBot.map (Nat.cast : ℕ → ℤ) m₀.degree ≤ (((2 * (k : ℤ) - 2 : ℤ)) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) f₀.degree ≤ (((2 * (k : ℤ) - 2 : ℤ)) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) g₀.degree ≤ (((2 * (k : ℤ) - 2 : ℤ)) : WithBot ℤ) ∧
      m = P * m₀ ∧ f = P * f₀ ∧ g = P * g₀) := by
  have hu_ne : A₁ ≠ 0 ∨ B₁ ≠ 0 ∨ C₁ ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl, rfl⟩
    exact one_ne_zero (hind 1 0 (by simp) (by simp) (by simp)).1
  have hv_ne : A₂ ≠ 0 ∨ B₂ ≠ 0 ∨ C₂ ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl, rfl⟩
    exact one_ne_zero (hind 0 1 (by simp) (by simp) (by simp)).2
  by_cases hW : B₁ * C₂ - C₁ * B₂ = 0 ∧ C₁ * A₂ - A₁ * C₂ = 0 ∧ A₁ * B₂ - B₁ * A₂ = 0
  · left
    obtain ⟨a, A₀, B₀, C₀, α, β, γ, ha, hA₁, hB₁, hC₁, hbez⟩ := exists_coprime_triple_factor hu_ne
    have hA₀B₂ : A₀ * B₂ = B₀ * A₂ := mul_left_cancel₀ ha (by
      calc a * (A₀ * B₂) = A₁ * B₂ := by rw [hA₁]; ring
        _ = B₁ * A₂ := sub_eq_zero.mp hW.2.2
        _ = a * (B₀ * A₂) := by rw [hB₁]; ring)
    have hA₀C₂ : A₀ * C₂ = C₀ * A₂ := mul_left_cancel₀ ha (by
      calc a * (A₀ * C₂) = A₁ * C₂ := by rw [hA₁]; ring
        _ = C₁ * A₂ := (sub_eq_zero.mp hW.2.1).symm
        _ = a * (C₀ * A₂) := by rw [hC₁]; ring)
    have hB₀C₂ : B₀ * C₂ = C₀ * B₂ := mul_left_cancel₀ ha (by
      calc a * (B₀ * C₂) = B₁ * C₂ := by rw [hB₁]; ring
        _ = C₁ * B₂ := sub_eq_zero.mp hW.1
        _ = a * (C₀ * B₂) := by rw [hC₁]; ring)
    let q : F[X] := α * A₂ + β * B₂ + γ * C₂
    have hA₂ : A₂ = q * A₀ := by
      dsimp only [q]; linear_combination (norm := ring) -A₂ * hbez - β * hA₀B₂ - γ * hA₀C₂
    have hB₂ : B₂ = q * B₀ := by
      dsimp only [q]; linear_combination (norm := ring) -B₂ * hbez + α * hA₀B₂ - γ * hB₀C₂
    have hC₂ : C₂ = q * C₀ := by
      dsimp only [q]; linear_combination (norm := ring) -C₂ * hbez + α * hA₀C₂ + β * hB₀C₂
    have hq : q ≠ 0 := fun hq0 ↦ by
      rw [hq0, zero_mul] at hA₂ hB₂ hC₂; rcases hv_ne with h | h | h <;> exact h (by assumption)
    have hdeg_pos : 1 ≤ a.natDegree ∨ 1 ≤ q.natDegree := by
      by_contra h0; push Not at h0
      obtain ⟨ca, ha_eq⟩ : ∃ ca : F, a = Polynomial.C ca :=
        ⟨a.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
      obtain ⟨cq, hq_eq⟩ : ∃ cq : F, q = Polynomial.C cq :=
        ⟨q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
      have hcq : cq ≠ 0 := fun hc ↦ hq (by rw [hq_eq, hc, Polynomial.C_0])
      exact hcq (hind cq (-ca) (by rw [map_neg, hA₁, hA₂, ha_eq, hq_eq]; ring)
        (by rw [map_neg, hB₁, hB₂, ha_eq, hq_eq]; ring)
        (by rw [map_neg, hC₁, hC₂, ha_eq, hq_eq]; ring)).1
    have hA₀_ne : A₀ ≠ 0 ∨ B₀ ≠ 0 ∨ C₀ ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl, rfl⟩; simp at hbez
    have hrel₀ : A₀ * m + B₀ * f + C₀ * g = 0 := mul_left_cancel₀ ha (by
      calc a * (A₀ * m + B₀ * f + C₀ * g) = (a * A₀) * m + (a * B₀) * f + (a * C₀) * g := by ring
        _ = a * 0 := by rw [← hA₁, ← hB₁, ← hC₁, hrel₁, mul_zero])
    rcases hdeg_pos with ha1 | hq1
    · exact ⟨A₀, B₀, C₀, hA₀_ne,
        map_degree_le_sub_two_of_mul_mem_degreeLT ha ha1 (hA₁ ▸ hA₁_m),
        map_degree_le_sub_two_of_mul_mem_degreeLT ha ha1 (hB₁ ▸ hB₁_m),
        map_degree_le_sub_two_of_mul_mem_degreeLT ha ha1 (hC₁ ▸ hC₁_m), hrel₀⟩
    · exact ⟨A₀, B₀, C₀, hA₀_ne,
        map_degree_le_sub_two_of_mul_mem_degreeLT hq hq1 (hA₂ ▸ hA₂_m),
        map_degree_le_sub_two_of_mul_mem_degreeLT hq hq1 (hB₂ ▸ hB₂_m),
        map_degree_le_sub_two_of_mul_mem_degreeLT hq hq1 (hC₂ ▸ hC₂_m), hrel₀⟩
  · right
    have hW_ne : B₁ * C₂ - C₁ * B₂ ≠ 0 ∨ C₁ * A₂ - A₁ * C₂ ≠ 0 ∨ A₁ * B₂ - B₁ * A₂ ≠ 0 := by
      push Not at hW
      by_cases h1 : B₁ * C₂ - C₁ * B₂ = 0
      · by_cases h2 : C₁ * A₂ - A₁ * C₂ = 0
        · exact Or.inr (Or.inr (hW h1 h2))
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    obtain ⟨d, m₀, f₀, g₀, α, β, γ, hd, hW₁, hW₂, hW₃, hbez⟩ := exists_coprime_triple_factor hW_ne
    have hmf : m₀ * f = f₀ * m := mul_left_cancel₀ hd (by
      have hcr : (B₁ * C₂ - C₁ * B₂) * f - (C₁ * A₂ - A₁ * C₂) * m = 0 := by
        linear_combination (norm := ring) C₂ * hrel₁ - C₁ * hrel₂
      rw [hW₁, hW₂] at hcr; linear_combination (norm := ring) hcr)
    have hmg : m₀ * g = g₀ * m := mul_left_cancel₀ hd (by
      have hcr : (B₁ * C₂ - C₁ * B₂) * g - (A₁ * B₂ - B₁ * A₂) * m = 0 := by
        linear_combination (norm := ring) B₁ * hrel₂ - B₂ * hrel₁
      rw [hW₁, hW₃] at hcr; linear_combination (norm := ring) hcr)
    have hfg : f₀ * g = g₀ * f := mul_left_cancel₀ hd (by
      have hcr : (C₁ * A₂ - A₁ * C₂) * g - (A₁ * B₂ - B₁ * A₂) * f = 0 := by
        linear_combination (norm := ring) A₂ * hrel₁ - A₁ * hrel₂
      rw [hW₂, hW₃] at hcr; linear_combination (norm := ring) hcr)
    let P : F[X] := α * m + β * f + γ * g
    have hmP : m = P * m₀ := by
      dsimp only [P]; linear_combination (norm := ring) -m * hbez - β * hmf - γ * hmg
    have hfP : f = P * f₀ := by
      dsimp only [P]; linear_combination (norm := ring) -f * hbez + α * hmf - γ * hfg
    have hgP : g = P * g₀ := by
      dsimp only [P]; linear_combination (norm := ring) -g * hbez + α * hmg + β * hfg
    have hP : P ≠ 0 := fun hP0 ↦ by
      rw [hP0, zero_mul] at hmP hfP hgP; exact hmfg0 ⟨hmP, hfP, hgP⟩
    exact ⟨P, m₀, f₀, g₀, hP,
      map_degree_le_of_mul_eq hd hW₁
        (map_degree_det_le_two_mul_sub_two hk1 hB₁_m hC₁_m hB₂_m hC₂_m),
      map_degree_le_of_mul_eq hd hW₂
        (map_degree_det_le_two_mul_sub_two hk1 hC₁_m hA₁_m hC₂_m hA₂_m),
      map_degree_le_of_mul_eq hd hW₃
        (map_degree_det_le_two_mul_sub_two hk1 hA₁_m hB₁_m hA₂_m hB₂_m), hmP, hfP, hgP⟩
/-- Classification of polynomial triples with two independent low-degree syzygies: over any field
$F$, if $\dim_F \mathcal{R}_k(m, f, g) \ge 2$, then either there exists a nonzero syzygy
$A m + B f + C g = 0$ with $\deg A, \deg B, \deg C \le k - 2$, or $m, f, g$ share a nonzero common
factor $P$ with quotients $m_0, f_0, g_0$ of degree at most $2 k - 2$. -/
theorem two_syzygy_classification {F : Type*} [Field F] {k : ℕ} {m f g : F[X]}
    (hdim : 2 ≤ Module.finrank F (relationSpace F k m f g)) :
    (∃ A B C : F[X], (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) A.degree ≤ (((k : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) B.degree ≤ (((k : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) C.degree ≤ (((k : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
      A * m + B * f + C * g = 0) ∨
    (∃ P m₀ f₀ g₀ : F[X], P ≠ 0 ∧
      WithBot.map (Nat.cast : ℕ → ℤ) m₀.degree ≤ (((2 * (k : ℤ) - 2 : ℤ)) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) f₀.degree ≤ (((2 * (k : ℤ) - 2 : ℤ)) : WithBot ℤ) ∧
      WithBot.map (Nat.cast : ℕ → ℤ) g₀.degree ≤ (((2 * (k : ℤ) - 2 : ℤ)) : WithBot ℤ) ∧
      m = P * m₀ ∧ f = P * f₀ ∧ g = P * g₀) := by
  have hk1 : 1 ≤ k := by have hle := finrank_relationSpace_le F k m f g; omega
  by_cases hmfg0 : m = 0 ∧ f = 0 ∧ g = 0
  · rcases hmfg0 with ⟨rfl, rfl, rfl⟩
    exact Or.inr ⟨1, 0, 0, 0, one_ne_zero, by simp, by simp, by simp, by simp, by simp, by simp⟩
  let b := Module.finBasis F (relationSpace F k m f g)
  let i₀ : Fin (Module.finrank F (relationSpace F k m f g)) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank F (relationSpace F k m f g)) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  have hlin : ∀ c₁ c₂ : F, c₁ • b i₀ + c₂ • b i₁ = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ hcomb ↦ by
    have h0 := congrArg (fun x ↦ (b.repr x) i₀) hcomb
    have h1 := congrArg (fun x ↦ (b.repr x) i₁) hcomb
    rw [map_add, map_smul, map_smul, map_zero, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi₀₁, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero] at h0
    rw [map_add, map_smul, map_smul, map_zero, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      Finsupp.single_eq_of_ne hi₀₁.symm, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul,
      mul_zero, mul_one, zero_add] at h1
    exact ⟨h0, h1⟩
  exact two_syzygy_of_indep_relations hk1 hmfg0
    (b i₀).1.1.2 (b i₀).1.2.1.2 (b i₀).1.2.2.2 (b i₁).1.1.2 (b i₁).1.2.1.2 (b i₁).1.2.2.2
    ((mem_relationSpace_iff F).mp (b i₀).2) ((mem_relationSpace_iff F).mp (b i₁).2)
    fun c₁ c₂ hA hB hC ↦ hlin c₁ c₂ (Subtype.ext (Prod.ext (Subtype.ext (by
      simpa [Polynomial.smul_eq_C_mul] using hA))
      (Prod.ext (Subtype.ext (by simpa [Polynomial.smul_eq_C_mul] using hB))
        (Subtype.ext (by simpa [Polynomial.smul_eq_C_mul] using hC)))))
/-- Natural-degree form of `two_syzygy_classification` for $k \ge 2$: if
$\dim_F \mathcal{R}_k(m, f, g) \ge 2$, then either there exists a nonzero syzygy
$A m + B f + C g = 0$ with `natDegree` at most $k - 2$, or $m = P m_0$, $f = P f_0$, $g = P g_0$
with $P \neq 0$ and quotients of `natDegree` at most $2 k - 2$. -/
theorem two_syzygy_classification_natDegree {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    {m f g : F[X]} (hdim : 2 ≤ Module.finrank F (relationSpace F k m f g)) :
    (∃ A B C : F[X], (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ A.natDegree ≤ k - 2 ∧ B.natDegree ≤ k - 2 ∧
      C.natDegree ≤ k - 2 ∧ A * m + B * f + C * g = 0) ∨
    (∃ P m₀ f₀ g₀ : F[X], P ≠ 0 ∧ m₀.natDegree ≤ 2 * k - 2 ∧ f₀.natDegree ≤ 2 * k - 2 ∧
      g₀.natDegree ≤ 2 * k - 2 ∧ m = P * m₀ ∧ f = P * f₀ ∧ g = P * g₀) := by
  have hconv : ∀ {p : F[X]} {n : ℕ},
      WithBot.map (Nat.cast : ℕ → ℤ) p.degree ≤ ((n : ℤ) : WithBot ℤ) → p.natDegree ≤ n := by
    intro p n h; rw [map_degree_le_int_iff] at h; rcases h with rfl | hle <;> [simp; omega]
  rcases two_syzygy_classification hdim with
    ⟨A, B, C, hne, hA, hB, hC, hrel⟩ | ⟨P, m₀, f₀, g₀, hP, hm₀, hf₀, hg₀, hm, hf, hg⟩
  · rw [show ((k : ℤ) - 2 : ℤ) = ((k - 2 : ℕ) : ℤ) by omega] at hA hB hC
    exact Or.inl ⟨A, B, C, hne, hconv hA, hconv hB, hconv hC, hrel⟩
  · rw [show (2 * (k : ℤ) - 2 : ℤ) = ((2 * k - 2 : ℕ) : ℤ) by omega] at hm₀ hf₀ hg₀
    exact Or.inr ⟨P, m₀, f₀, g₀, hP, hconv hm₀, hconv hf₀, hconv hg₀, hm, hf, hg⟩

/-! #### Explicit $k = 3$ Type-(i) and Type-(ii) sharpness examples over $\mathbb{F}_2$ -/

private lemma add_self_poly_zmod2 (p : (ZMod 2)[X]) : p + p = 0 := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  calc p + p = (1 : ZMod 2) • p + (1 : ZMod 2) • p := by simp
    _ = (1 + 1 : ZMod 2) • p := (add_smul 1 1 p).symm
    _ = 0 := by rw [h2, zero_smul]
private lemma two_le_finrank_submodule_of_independent {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {S : Submodule F V} {u v : S}
    (hind : ∀ c₁ c₂ : F, c₁ • u + c₂ • v = 0 → c₁ = 0 ∧ c₂ = 0) :
    2 ≤ Module.finrank F S := by
  have hli : LinearIndependent F ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    have h01 := hind (c 0) (c 1) hc; intro i; fin_cases i <;> [exact h01.1; exact h01.2]
  exact hli.fintype_card_le_finrank
/-- At $k = 3$ over $\mathbb{F}_2$, the triple $(T^5, 1, T^5 + 1)$ has at least two independent
degree-$< 3$ syzygies. -/
theorem two_le_finrank_relationSpace_typeOneExample :
    2 ≤ Module.finrank (ZMod 2)
      (relationSpace (ZMod 2) 3 (Polynomial.X ^ 5) 1 (Polynomial.X ^ 5 + 1)) := by
  have h1 : (1 : (ZMod 2)[X]) ∈ Polynomial.degreeLT (ZMod 2) 3 :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_one_le.trans_lt (by decide))
  have hX : (Polynomial.X : (ZMod 2)[X]) ∈ Polynomial.degreeLT (ZMod 2) 3 :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_X_le.trans_lt (by decide))
  have hbase : (1 : (ZMod 2)[X]) * Polynomial.X ^ 5 + 1 * 1 + 1 * (Polynomial.X ^ 5 + 1) = 0 := by
    calc (1 : (ZMod 2)[X]) * Polynomial.X ^ 5 + 1 * 1 + 1 * (Polynomial.X ^ 5 + 1)
        = (Polynomial.X ^ 5 + 1) + (Polynomial.X ^ 5 + 1) := by ring
      _ = 0 := add_self_poly_zmod2 _
  let u : relationSpace (ZMod 2) 3 (Polynomial.X ^ 5) 1 (Polynomial.X ^ 5 + 1) :=
    ⟨(⟨1, h1⟩, ⟨1, h1⟩, ⟨1, h1⟩), (mk_mem_relationSpace_iff (ZMod 2)).mpr hbase⟩
  let v : relationSpace (ZMod 2) 3 (Polynomial.X ^ 5) 1 (Polynomial.X ^ 5 + 1) :=
    ⟨(⟨Polynomial.X, hX⟩, ⟨Polynomial.X, hX⟩, ⟨Polynomial.X, hX⟩),
      (mk_mem_relationSpace_iff (ZMod 2)).mpr (by
        calc Polynomial.X * Polynomial.X ^ 5 + Polynomial.X * 1 +
              Polynomial.X * (Polynomial.X ^ 5 + 1)
            = Polynomial.X * (1 * Polynomial.X ^ 5 + 1 * 1 + 1 * (Polynomial.X ^ 5 + 1)) := by ring
          _ = 0 := by rw [hbase, mul_zero])⟩
  refine two_le_finrank_submodule_of_independent (u := u) (v := v) fun c₁ c₂ h ↦ ?_
  have hp : Polynomial.C c₁ * 1 + Polynomial.C c₂ * Polynomial.X = 0 := by
    simpa [u, v, Polynomial.smul_eq_C_mul] using congrArg (fun x ↦ x.1.1.1) h
  exact ⟨by simpa using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp,
    by simpa using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hp⟩
/-- The $k = 3$ triple $(T^5, 1, T^5 + 1)$ over $\mathbb{F}_2$ satisfies the low-degree syzygy
alternative ($\deg A, \deg B, \deg C \le 1$). -/
theorem exists_low_degree_syzygy_typeOneExample :
    ∃ A B C : (ZMod 2)[X], (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ A.natDegree ≤ 1 ∧ B.natDegree ≤ 1 ∧
      C.natDegree ≤ 1 ∧ A * Polynomial.X ^ 5 + B * 1 + C * (Polynomial.X ^ 5 + 1) = 0 :=
  ⟨1, 1, 1, Or.inl one_ne_zero, by simp, by simp, by simp, by
    calc (1 : (ZMod 2)[X]) * Polynomial.X ^ 5 + 1 * 1 + 1 * (Polynomial.X ^ 5 + 1)
        = (Polynomial.X ^ 5 + 1) + (Polynomial.X ^ 5 + 1) := by ring
      _ = 0 := add_self_poly_zmod2 _⟩
/-- Sharpness of the first alternative in `two_syzygy_classification`: the $k = 3$ triple
$(T^5, 1, T^5 + 1)$ over $\mathbb{F}_2$ has $\dim_{\mathbb{F}_2} \mathcal{R}_3 \ge 2$ yet admits
no common-factor decomposition with quotients of degree at most $2 k - 2 = 4$. -/
theorem not_exists_common_factor_packet_typeOneExample :
    ¬ ∃ P m₀ f₀ g₀ : (ZMod 2)[X], P ≠ 0 ∧ m₀.natDegree ≤ 4 ∧ f₀.natDegree ≤ 4 ∧ g₀.natDegree ≤ 4 ∧
      (Polynomial.X ^ 5 : (ZMod 2)[X]) = P * m₀ ∧ (1 : (ZMod 2)[X]) = P * f₀ ∧
      (Polynomial.X ^ 5 + 1 : (ZMod 2)[X]) = P * g₀ := by
  rintro ⟨P, m₀, f₀, _, hP, hm₀, _, _, hm, hf, _⟩
  have hf₀ : f₀ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hf; exact hf)
  have hP_deg : P.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hf
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hP hf₀] at hdeg; omega
  have hX5_ne : (Polynomial.X ^ 5 : (ZMod 2)[X]) ≠ 0 := pow_ne_zero 5 Polynomial.X_ne_zero
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ hX5_ne (by rw [h0, mul_zero] at hm; exact hm)
  have hm_deg := congrArg Polynomial.natDegree hm
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul hP hm₀_ne, hP_deg, zero_add] at hm_deg
  omega
/-- At $k = 3$ over $\mathbb{F}_2$, the common-factor triple $(T, T^3, T^5)$ has at least two
independent degree-$< 3$ syzygies. -/
theorem two_le_finrank_relationSpace_typeTwoExample :
    2 ≤ Module.finrank (ZMod 2)
      (relationSpace (ZMod 2) 3 Polynomial.X (Polynomial.X ^ 3) (Polynomial.X ^ 5)) := by
  have h0 : (0 : (ZMod 2)[X]) ∈ Polynomial.degreeLT (ZMod 2) 3 := Submodule.zero_mem _
  have h1 : (1 : (ZMod 2)[X]) ∈ Polynomial.degreeLT (ZMod 2) 3 :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_one_le.trans_lt (by decide))
  have hX2 : (Polynomial.X ^ 2 : (ZMod 2)[X]) ∈ Polynomial.degreeLT (ZMod 2) 3 :=
    Polynomial.mem_degreeLT.mpr ((Polynomial.degree_X_pow_le 2).trans_lt (by decide))
  let u : relationSpace (ZMod 2) 3 Polynomial.X (Polynomial.X ^ 3) (Polynomial.X ^ 5) :=
    ⟨(⟨Polynomial.X ^ 2, hX2⟩, ⟨1, h1⟩, ⟨0, h0⟩), (mk_mem_relationSpace_iff (ZMod 2)).mpr (by
      calc Polynomial.X ^ 2 * Polynomial.X + 1 * Polynomial.X ^ 3 + 0 * Polynomial.X ^ 5
          = Polynomial.X ^ 3 + Polynomial.X ^ 3 := by ring
        _ = 0 := add_self_poly_zmod2 _)⟩
  let v : relationSpace (ZMod 2) 3 Polynomial.X (Polynomial.X ^ 3) (Polynomial.X ^ 5) :=
    ⟨(⟨0, h0⟩, ⟨Polynomial.X ^ 2, hX2⟩, ⟨1, h1⟩), (mk_mem_relationSpace_iff (ZMod 2)).mpr (by
      calc 0 * Polynomial.X + Polynomial.X ^ 2 * Polynomial.X ^ 3 + 1 * Polynomial.X ^ 5
          = Polynomial.X ^ 5 + Polynomial.X ^ 5 := by ring
        _ = 0 := add_self_poly_zmod2 _)⟩
  refine two_le_finrank_submodule_of_independent (u := u) (v := v) fun c₁ c₂ h ↦ ?_
  have h3 : Polynomial.C c₁ * 0 + Polynomial.C c₂ * 1 = 0 := by
    simpa [u, v, Polynomial.smul_eq_C_mul] using congrArg (fun x ↦ x.1.2.2.1) h
  have hc₂ : c₂ = 0 := by simpa using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h3
  have h2 : Polynomial.C c₁ * 1 + Polynomial.C c₂ * Polynomial.X ^ 2 = 0 := by
    simpa [u, v, Polynomial.smul_eq_C_mul] using congrArg (fun x ↦ x.1.2.1.1) h
  exact ⟨by simpa [hc₂] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h2, hc₂⟩
/-- The $k = 3$ triple $(T, T^3, T^5)$ over $\mathbb{F}_2$ satisfies the common-factor packet
alternative with $P = T$ and quotients $(1, T^2, T^4)$ of degree at most $4$. -/
theorem exists_common_factor_packet_typeTwoExample :
    ∃ P m₀ f₀ g₀ : (ZMod 2)[X], P ≠ 0 ∧ m₀.natDegree ≤ 4 ∧ f₀.natDegree ≤ 4 ∧ g₀.natDegree ≤ 4 ∧
      (Polynomial.X : (ZMod 2)[X]) = P * m₀ ∧ (Polynomial.X ^ 3 : (ZMod 2)[X]) = P * f₀ ∧
      (Polynomial.X ^ 5 : (ZMod 2)[X]) = P * g₀ :=
  ⟨Polynomial.X, 1, Polynomial.X ^ 2, Polynomial.X ^ 4, Polynomial.X_ne_zero,
    by simp, by simp, by simp, by ring, by ring, by ring⟩
/-- Sharpness of the second alternative in `two_syzygy_classification`: the $k = 3$ triple
$(T, T^3, T^5)$ over $\mathbb{F}_2$ has $\dim_{\mathbb{F}_2} \mathcal{R}_3 \ge 2$ yet admits no
nonzero syzygy with $\deg A, \deg B, \deg C \le k - 2 = 1$. -/
theorem not_exists_low_degree_syzygy_typeTwoExample :
    ¬ ∃ A B C : (ZMod 2)[X], (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ A.natDegree ≤ 1 ∧ B.natDegree ≤ 1 ∧
      C.natDegree ≤ 1 ∧ A * Polynomial.X + B * Polynomial.X ^ 3 + C * Polynomial.X ^ 5 = 0 := by
  rintro ⟨A, B, C, hne, hA, hB, _, hrel⟩
  have hpoly_zero : ∀ {p : (ZMod 2)[X]}, p.natDegree ≤ 1 → p.coeff 0 = 0 → p.coeff 1 = 0 →
      p = 0 := fun {p} hp hp0 hp1 ↦ by
    ext j; rcases j with _ | _ | j <;>
      [simpa using hp0; simpa using hp1;
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]]
  have hA_eq : A = 0 := hpoly_zero hA
    (by simpa [mul_comm _ (Polynomial.X ^ _), Polynomial.coeff_X_pow_mul'] using
      congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hrel)
    (by simpa [mul_comm _ (Polynomial.X ^ _), Polynomial.coeff_X_pow_mul'] using
      congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hrel)
  rw [hA_eq, zero_mul, zero_add] at hrel
  have hB_eq : B = 0 := hpoly_zero hB
    (by simpa [mul_comm _ (Polynomial.X ^ _), Polynomial.coeff_X_pow_mul'] using
      congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) hrel)
    (by simpa [mul_comm _ (Polynomial.X ^ _), Polynomial.coeff_X_pow_mul'] using
      congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 4) hrel)
  rw [hB_eq, zero_mul, zero_add] at hrel
  have hC_eq : C = 0 := (mul_eq_zero.mp hrel).resolve_right (pow_ne_zero 5 Polynomial.X_ne_zero)
  rcases hne with h | h | h <;> [exact h hA_eq; exact h hB_eq; exact h hC_eq]

end TwoSyzygyClassification

/-! ### Section 7.3: Packet-free covering sequences and the half-way theorem -/

section PacketFree

/-- Unordered pairs $\{i, j\} \subseteq I$ whose speed triple $(m, f_i, f_j)$ has at least two
independent degree-$< k$ syzygies ($\dim_F \mathcal{R}_k(m, f_i, f_j) \ge 2$). -/
noncomputable def harmfulPairs (F : Type*) [Field F] (k : ℕ) (m : F[X])
    {α : Type*} (f : α → F[X]) (I : Finset α) : Finset (Finset α) := by
  classical
  exact (I.powersetCard 2).filter fun s ↦
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 2 ≤ Module.finrank F (relationSpace F k m (f i) (f j))
lemma harmfulPairs_def (F : Type*) [Field F] (k : ℕ) (m : F[X])
    {α : Type*} (f : α → F[X]) (I : Finset α) :
    harmfulPairs F k m f I = by
      classical
      exact (I.powersetCard 2).filter fun s ↦
        ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 2 ≤ Module.finrank F (relationSpace F k m (f i) (f j)) := by
  rfl
@[simp, grind =] theorem mem_harmfulPairs_iff {F : Type*} [Field F] {k : ℕ} {m : F[X]}
    {α : Type*} {f : α → F[X]} {I s : Finset α} :
    s ∈ harmfulPairs F k m f I ↔ s ∈ I.powersetCard 2 ∧
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 2 ≤ Module.finrank F (relationSpace F k m (f i) (f j)) := by
  classical rw [harmfulPairs_def, Finset.mem_filter]
/-- Equivalence between `(harmfulPairs F k m f I).card` and the explicit `powersetCard 2` filter
cardinality. -/
theorem card_harmfulPairs_eq_card_filter (F : Type*) [Field F] (k : ℕ) (m : F[X])
    {α : Type*} (f : α → F[X]) (I : Finset α)
    [DecidablePred fun s : Finset α ↦
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 2 ≤ Module.finrank F (relationSpace F k m (f i) (f j))] :
    (harmfulPairs F k m f I).card =
      ((I.powersetCard 2).filter fun s ↦
        ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 2 ≤ Module.finrank F (relationSpace F k m (f i) (f j))).card := by
  congr 1; ext s; simp
@[simp, grind =] theorem harmfulPairs_of_card_lt_two {F : Type*} [Field F] {k : ℕ} {m : F[X]}
    {α : Type*} {f : α → F[X]} {I : Finset α} (hI : I.card < 2) :
    harmfulPairs F k m f I = ∅ := by ext s; simp [Finset.powersetCard_eq_empty.mpr hI]
/-- A sequence of covering families $\mathcal{F}_n \subseteq F_n[T]$ of maximum degree at most
$D_n$ along a filter $l$ with $|F_n| \to \infty$ and fixed $k \ge 1$ is *packet-free* if
$|\mathcal{F}_n| = q_n^k + O(q_n^{k-1})$ and its kernels can be ordered so that, outside $o(q_n^k)$
exceptional indices, each typical index $m$ admits a predecessor set $I_m \subseteq \{i < m\}$ of
size $(1 - o(1)) q_n^{k-1}$ whose pairwise intersections $K_m \cap K_i$ ($i \in I_m$) are distinct
of generic size $q_n^{D_n - k}$ and contain only $o(q_n^k)$ unordered pairs with
$\dim_{F_n} \mathcal{R}_k(f_m, f_i, f_j) \ge 2$. -/
def IsPacketFreeSequence {ι : Type*} (l : Filter ι) (F : ι → Type*)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] (k : ℕ) (D : ι → ℕ)
    (cF : ∀ n, Finset (F n)[X]) : Prop :=
  let q : ι → ℝ := fun n ↦ (Fintype.card (F n) : ℝ)
  1 ≤ k ∧ Filter.Tendsto (fun n ↦ Fintype.card (F n)) l Filter.atTop ∧
    (∀ᶠ n in l, (∀ f ∈ cF n, f ≠ 0 ∧ f.natDegree ≤ D n) ∧
      loneliness (F n) (cF n) < (q n) ^ (-(k : ℤ))) ∧
    (∃ C : ℝ, ∀ᶠ n in l, ((cF n).card : ℝ) ≤ (q n) ^ k + C * (q n) ^ (k - 1)) ∧
    ∃ (ord : ∀ n, Fin (cF n).card ≃ cF n) (G : ∀ n, Finset (Fin (cF n).card))
      (I : ∀ n, Fin (cF n).card → Finset (Fin (cF n).card)),
      let K := fun n (m : Fin (cF n).card) ↦ circulantKernel (F n) (D n) k (ord n m).1
      (∀ n m, ∀ i ∈ I n m, i < m) ∧
        Filter.Tendsto (fun n ↦ ((Finset.univ \ G n).card : ℝ) / (q n) ^ k) l (nhds 0) ∧
        (∃ δ₁ : ι → ℝ, Filter.Tendsto δ₁ l (nhds 0) ∧ ∀ᶠ n in l, ∀ m ∈ G n,
          |((I n m).card : ℝ) - (q n) ^ (k - 1)| ≤ δ₁ n * (q n) ^ (k - 1)) ∧
        (∀ᶠ n in l, ∀ m ∈ G n, Set.InjOn (fun i ↦ K n m ⊓ K n i) (I n m) ∧
          ∀ i ∈ I n m, (Fintype.card ↥(K n m ⊓ K n i) : ℝ) = (q n) ^ ((D n : ℤ) - (k : ℤ))) ∧
        (∃ δ₂ : ι → ℝ, Filter.Tendsto δ₂ l (nhds 0) ∧ ∀ᶠ n in l, ∀ m ∈ G n,
          ((harmfulPairs (F n) k (ord n m).1 (fun i ↦ (ord n i).1) (I n m)).card : ℝ) ≤
            δ₂ n * (q n) ^ k)
lemma IsPacketFreeSequence_def {ι : Type*} (l : Filter ι) (F : ι → Type*)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] (k : ℕ) (D : ι → ℕ)
    (cF : ∀ n, Finset (F n)[X]) :
    IsPacketFreeSequence l F k D cF ↔
      let q : ι → ℝ := fun n ↦ (Fintype.card (F n) : ℝ)
      1 ≤ k ∧ Filter.Tendsto (fun n ↦ Fintype.card (F n)) l Filter.atTop ∧
        (∀ᶠ n in l, (∀ f ∈ cF n, f ≠ 0 ∧ f.natDegree ≤ D n) ∧
          loneliness (F n) (cF n) < (q n) ^ (-(k : ℤ))) ∧
        (∃ C : ℝ, ∀ᶠ n in l, ((cF n).card : ℝ) ≤ (q n) ^ k + C * (q n) ^ (k - 1)) ∧
        ∃ (ord : ∀ n, Fin (cF n).card ≃ cF n) (G : ∀ n, Finset (Fin (cF n).card))
          (I : ∀ n, Fin (cF n).card → Finset (Fin (cF n).card)),
          let K := fun n (m : Fin (cF n).card) ↦ circulantKernel (F n) (D n) k (ord n m).1
          (∀ n m, ∀ i ∈ I n m, i < m) ∧
            Filter.Tendsto (fun n ↦ ((Finset.univ \ G n).card : ℝ) / (q n) ^ k) l (nhds 0) ∧
            (∃ δ₁ : ι → ℝ, Filter.Tendsto δ₁ l (nhds 0) ∧ ∀ᶠ n in l, ∀ m ∈ G n,
              |((I n m).card : ℝ) - (q n) ^ (k - 1)| ≤ δ₁ n * (q n) ^ (k - 1)) ∧
            (∀ᶠ n in l, ∀ m ∈ G n, Set.InjOn (fun i ↦ K n m ⊓ K n i) (I n m) ∧
              ∀ i ∈ I n m, (Fintype.card ↥(K n m ⊓ K n i) : ℝ) = (q n) ^ ((D n : ℤ) - (k : ℤ))) ∧
            (∃ δ₂ : ι → ℝ, Filter.Tendsto δ₂ l (nhds 0) ∧ ∀ᶠ n in l, ∀ m ∈ G n,
              ((harmfulPairs (F n) k (ord n m).1 (fun i ↦ (ord n i).1) (I n m)).card : ℝ) ≤
                δ₂ n * (q n) ^ k) := by rfl
private lemma card_inf_pair_le_of_injOn {F : Type*} [Field F] [Fintype F]
    (hq : 1 < (Fintype.card F : ℝ)) {D k : ℕ} {m : F[X]} {α : Type*} {f : α → F[X]}
    {I : Finset α} (hinj : Set.InjOn (fun i ↦ circulantKernel F D k m ⊓ circulantKernel F D k (f i))
      (I : Set α))
    (hcard : ∀ i ∈ I, (Fintype.card ↥(circulantKernel F D k m ⊓ circulantKernel F D k (f i)) : ℝ) =
      (Fintype.card F : ℝ) ^ ((D : ℤ) - (k : ℤ)))
    {i j : α} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    [Fintype ↥((circulantKernel F D k m ⊓ circulantKernel F D k (f i)) ⊓
      (circulantKernel F D k m ⊓ circulantKernel F D k (f j)))] :
    (Fintype.card ↥((circulantKernel F D k m ⊓ circulantKernel F D k (f i)) ⊓
      (circulantKernel F D k m ⊓ circulantKernel F D k (f j))) : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((D : ℤ) - (k : ℤ) - 1) := by
  let V₁ := circulantKernel F D k m ⊓ circulantKernel F D k (f i)
  let V₂ := circulantKernel F D k m ⊓ circulantKernel F D k (f j)
  have hne : V₁ ≠ V₂ := fun heq ↦ hij (hinj hi hj heq)
  have hfin : ∀ {W : Submodule F (Polynomial.degreeLT F (D + k))},
      (Fintype.card ↥W : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - (k : ℤ)) →
        (Module.finrank F W : ℤ) = (D : ℤ) - (k : ℤ) := fun {W} hW ↦ by
    have hpow : (Fintype.card ↥W : ℝ) = (Fintype.card F : ℝ) ^ (Module.finrank F W : ℤ) := by
      rw [Module.card_eq_pow_finrank (K := F), Nat.cast_pow, zpow_natCast]
    exact zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne' (hpow.symm.trans hW)
  have hr₁ : (Module.finrank F V₁ : ℤ) = (D : ℤ) - (k : ℤ) := hfin (hcard i hi)
  have hr₂ : (Module.finrank F V₂ : ℤ) = (D : ℤ) - (k : ℤ) := hfin (hcard j hj)
  have hr_lt : Module.finrank F ↥(V₁ ⊓ V₂) < Module.finrank F V₁ :=
    lt_of_le_of_ne (Submodule.finrank_mono inf_le_left) fun hfr ↦ by
      have hV₁_eq : V₁ ⊓ V₂ = V₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left hfr
      exact hne (Submodule.eq_of_le_of_finrank_eq (hV₁_eq ▸ inf_le_right) (by omega))
  dsimp only [V₁, V₂] at hr₁ hr_lt
  rw [Module.card_eq_pow_finrank (K := F), Nat.cast_pow, ← zpow_natCast]
  exact (zpow_le_zpow_iff_right₀ hq).mpr (by omega)
private lemma card_inf_pair_le_of_not_harmful {F : Type*} [Field F] [Fintype F]
    (hq : 1 < (Fintype.card F : ℝ)) {D k : ℕ} {m : F[X]} (hm : m.natDegree ≤ D)
    {f₁ f₂ : F[X]} (hf₁ : f₁.natDegree ≤ D) (hf₂ : f₂.natDegree ≤ D)
    (hrank : Module.finrank F (relationSpace F k m f₁ f₂) ≤ 1)
    [Fintype ↥((circulantKernel F D k m ⊓ circulantKernel F D k f₁) ⊓
      (circulantKernel F D k m ⊓ circulantKernel F D k f₂))] :
    (Fintype.card ↥((circulantKernel F D k m ⊓ circulantKernel F D k f₁) ⊓
      (circulantKernel F D k m ⊓ circulantKernel F D k f₂)) : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((D : ℤ) - 2 * (k : ℤ) + 1) := by
  have heq : (circulantKernel F D k m ⊓ circulantKernel F D k f₁) ⊓
      (circulantKernel F D k m ⊓ circulantKernel F D k f₂) =
      circulantKernel F D k m ⊓ circulantKernel F D k f₁ ⊓ circulantKernel F D k f₂ := by
    ext x; simp only [Submodule.mem_inf]; tauto
  rw [Module.card_eq_pow_finrank (K := F), heq, ← Module.card_eq_pow_finrank (K := F),
    card_inf_circulantKernel_real F hm hf₁ hf₂]
  exact (zpow_le_zpow_iff_right₀ hq).mpr (by omega)
private lemma sum_sq_overlap_le {F : Type*} [Field F] [Fintype F]
    {D k : ℕ} {m : F[X]} (hm : m.natDegree ≤ D)
    {α : Type*} (f : α → F[X]) (hf : ∀ i, (f i).natDegree ≤ D) (I : Finset α)
    {d₁ d₂ : ℝ} (ht_up : (I.card : ℝ) ≤ (1 + d₁) * (Fintype.card F : ℝ) ^ ((k : ℤ) - 1))
    (hinj : Set.InjOn (fun i ↦ circulantKernel F D k m ⊓ circulantKernel F D k (f i)) (I : Set α))
    (hV_card : ∀ i ∈ I,
      (Fintype.card ↥(circulantKernel F D k m ⊓ circulantKernel F D k (f i)) : ℝ) =
        (Fintype.card F : ℝ) ^ ((D : ℤ) - (k : ℤ)))
    (hharm : ((harmfulPairs F k m f I).card : ℝ) ≤ d₂ * (Fintype.card F : ℝ) ^ k) :
    (∑ x : Polynomial.degreeLT F (D + k),
        (∑ i ∈ I, (by
          classical
          exact if x ∈ circulantKernel F D k m ⊓ circulantKernel F D k (f i)
            then (1 : ℝ) else 0)) ^ 2) ≤
      (2 + 3 * d₁ + d₁ ^ 2 + 2 * d₂) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 1) := by
  classical
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := zero_lt_one.trans hq1
  let q : ℝ := (Fintype.card F : ℝ)
  let V : α → Submodule F (Polynomial.degreeLT F (D + k)) :=
    fun i ↦ circulantKernel F D k m ⊓ circulantKernel F D k (f i)
  have hexp : ∀ x : Polynomial.degreeLT F (D + k),
      (∑ i ∈ I, if x ∈ V i then (1 : ℝ) else 0) ^ 2 =
        ∑ p ∈ I ×ˢ I, if x ∈ V p.1 ⊓ V p.2 then (1 : ℝ) else 0 := fun x ↦ by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : x ∈ V p.1 <;> by_cases h2 : x ∈ V p.2 <;> simp [Submodule.mem_inf, h1, h2]
  change (∑ x : Polynomial.degreeLT F (D + k), (∑ i ∈ I, if x ∈ V i then (1 : ℝ) else 0) ^ 2) ≤
    (2 + 3 * d₁ + d₁ ^ 2 + 2 * d₂) * q ^ ((D : ℤ) - 1)
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hpair_sum : ∀ p ∈ I ×ˢ I,
      (∑ x : Polynomial.degreeLT F (D + k), if x ∈ V p.1 ⊓ V p.2 then (1 : ℝ) else 0) =
        (Fintype.card ↥(V p.1 ⊓ V p.2) : ℝ) := fun p _ ↦ by
    rw [Finset.sum_boole, ← Fintype.card_subtype]
  rw [Finset.sum_congr rfl hpair_sum, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag I)]
  have hdiag : (∑ p ∈ I.diag, (Fintype.card ↥(V p.1 ⊓ V p.2) : ℝ)) =
      (I.card : ℝ) * q ^ ((D : ℤ) - (k : ℤ)) := by
    have hd_eq : ∀ p ∈ I.diag, (Fintype.card ↥(V p.1 ⊓ V p.2) : ℝ) = q ^ ((D : ℤ) - (k : ℤ)) := by
      rintro ⟨i, j⟩ hp; dsimp only
      obtain ⟨hi, hij_eq⟩ := Finset.mem_diag.mp hp; dsimp only at hi hij_eq; subst hij_eq
      have hc := hV_card i hi
      rw [Fintype.card_eq_nat_card] at hc ⊢
      rw [show V i ⊓ V i = V i from inf_idem (V i)]; exact hc
    rw [Finset.sum_congr rfl hd_eq, Finset.sum_const, Finset.diag_card, nsmul_eq_mul]
  let Hord := I.offDiag.filter fun p ↦ 2 ≤ Module.finrank F (relationSpace F k m (f p.1) (f p.2))
  have hHord_le : (Hord.card : ℝ) ≤ 2 * (harmfulPairs F k m f I).card := by
    have hsub : Hord ⊆ (harmfulPairs F k m f I).biUnion Finset.offDiag := fun p hp ↦ by
      obtain ⟨hp_off, hdim⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.mp hp_off
      refine Finset.mem_biUnion.mpr
        ⟨{p.1, p.2}, ?_, Finset.mem_offDiag.mpr ⟨by simp, by simp, hij⟩⟩
      rw [mem_harmfulPairs_iff, Finset.mem_powersetCard]
      refine ⟨⟨fun x hx ↦ ?_, Finset.card_pair hij⟩, p.1, by simp, p.2, by simp, hij, hdim⟩
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        [exact hi; exact Finset.mem_singleton.mp hx' ▸ hj]
    have hnat : Hord.card ≤ 2 * (harmfulPairs F k m f I).card := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      have hpair : ∀ s ∈ harmfulPairs F k m f I, s.offDiag.card = 2 := fun s hs ↦ by
        rw [Finset.offDiag_card, (Finset.mem_powersetCard.mp (mem_harmfulPairs_iff.mp hs).1).2]
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  have hoff : (∑ p ∈ I.offDiag, (Fintype.card ↥(V p.1 ⊓ V p.2) : ℝ)) ≤
      (I.card : ℝ) ^ 2 * q ^ ((D : ℤ) - 2 * (k : ℤ) + 1) +
        (Hord.card : ℝ) * q ^ ((D : ℤ) - (k : ℤ) - 1) := by
    have hterm : ∀ p ∈ I.offDiag, (Fintype.card ↥(V p.1 ⊓ V p.2) : ℝ) ≤
        q ^ ((D : ℤ) - 2 * (k : ℤ) + 1) +
          (if p ∈ Hord then (1 : ℝ) else 0) * q ^ ((D : ℤ) - (k : ℤ) - 1) := fun p hp ↦ by
      obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.mp hp
      split_ifs with hmem
      · rw [one_mul]
        linarith [card_inf_pair_le_of_injOn hq1 hinj hV_card hi hj hij,
          zpow_nonneg hq0.le ((D : ℤ) - 2 * (k : ℤ) + 1)]
      · rw [zero_mul, add_zero]
        have hh : ¬ 2 ≤ Module.finrank F (relationSpace F k m (f p.1) (f p.2)) :=
          fun h ↦ hmem (Finset.mem_filter.mpr ⟨hp, h⟩)
        exact card_inf_pair_le_of_not_harmful hq1 hm (hf p.1) (hf p.2) (by omega)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    have hoff_card : (I.offDiag.card : ℝ) ≤ (I.card : ℝ) ^ 2 := by
      have hnat : I.offDiag.card ≤ I.card * I.card := by
        rw [Finset.offDiag_card]; exact Nat.sub_le _ _
      simpa [sq] using (Nat.cast_le.mpr hnat : (I.offDiag.card : ℝ) ≤ _)
    linarith [mul_le_mul_of_nonneg_right hoff_card
      (zpow_nonneg hq0.le ((D : ℤ) - 2 * (k : ℤ) + 1))]
  have h1_up : (I.card : ℝ) * q ^ ((D : ℤ) - (k : ℤ)) ≤ (1 + d₁) * q ^ ((D : ℤ) - 1) := by
    calc (I.card : ℝ) * q ^ ((D : ℤ) - (k : ℤ))
        ≤ (1 + d₁) * q ^ ((k : ℤ) - 1) * q ^ ((D : ℤ) - (k : ℤ)) :=
          mul_le_mul_of_nonneg_right ht_up (zpow_nonneg hq0.le _)
      _ = (1 + d₁) * q ^ ((D : ℤ) - 1) := by rw [mul_assoc, ← zpow_add₀ hq0.ne']; congr 2; omega
  have h2_up : (I.card : ℝ) ^ 2 * q ^ ((D : ℤ) - 2 * (k : ℤ) + 1) ≤
      (1 + d₁) ^ 2 * q ^ ((D : ℤ) - 1) := by
    calc (I.card : ℝ) ^ 2 * q ^ ((D : ℤ) - 2 * (k : ℤ) + 1)
        ≤ ((1 + d₁) * q ^ ((k : ℤ) - 1)) ^ 2 * q ^ ((D : ℤ) - 2 * (k : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht_up 2)
            (zpow_nonneg hq0.le _)
      _ = (1 + d₁) ^ 2 * (q ^ ((k : ℤ) - 1) * q ^ ((k : ℤ) - 1) *
            q ^ ((D : ℤ) - 2 * (k : ℤ) + 1)) := by ring
      _ = (1 + d₁) ^ 2 * q ^ ((D : ℤ) - 1) := by
          rw [← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']; congr 2; omega
  have h3_up : (Hord.card : ℝ) * q ^ ((D : ℤ) - (k : ℤ) - 1) ≤ 2 * d₂ * q ^ ((D : ℤ) - 1) := by
    have hh_ord : (Hord.card : ℝ) ≤ 2 * d₂ * q ^ (k : ℤ) := by
      rw [zpow_natCast]; change ((harmfulPairs F k m f I).card : ℝ) ≤ d₂ * q ^ k at hharm; linarith
    calc (Hord.card : ℝ) * q ^ ((D : ℤ) - (k : ℤ) - 1)
        ≤ 2 * d₂ * q ^ (k : ℤ) * q ^ ((D : ℤ) - (k : ℤ) - 1) :=
          mul_le_mul_of_nonneg_right hh_ord (zpow_nonneg hq0.le _)
      _ = 2 * d₂ * q ^ ((D : ℤ) - 1) := by rw [mul_assoc, ← zpow_add₀ hq0.ne']; congr 2; omega
  linarith
private lemma card_union_overlap_lower_bound {F : Type*} [Field F] [Fintype F]
    {D k : ℕ} (hk : 1 ≤ k) {m : F[X]} (hm : m.natDegree ≤ D)
    {α : Type*} (f : α → F[X]) (hf : ∀ i, (f i).natDegree ≤ D) (I : Finset α)
    {d₁ d₂ : ℝ} (hd₁0 : 0 ≤ d₁) (hd₁_lt : d₁ ≤ 1 / 2) (hd₂0 : 0 ≤ d₂)
    (hI_card : |((I.card : ℝ) - (Fintype.card F : ℝ) ^ (k - 1))| ≤
      d₁ * (Fintype.card F : ℝ) ^ (k - 1))
    (hinj : Set.InjOn (fun i ↦ circulantKernel F D k m ⊓ circulantKernel F D k (f i)) (I : Set α))
    (hV_card : ∀ i ∈ I,
      (Fintype.card ↥(circulantKernel F D k m ⊓ circulantKernel F D k (f i)) : ℝ) =
        (Fintype.card F : ℝ) ^ ((D : ℤ) - (k : ℤ)))
    (hharm : ((harmfulPairs F k m f I).card : ℝ) ≤ d₂ * (Fintype.card F : ℝ) ^ k) :
    ((1 - d₁) ^ 2 / (2 + 3 * d₁ + d₁ ^ 2 + 2 * d₂)) * (Fintype.card F : ℝ) ^ ((D : ℤ) - 1) ≤
      (by
        classical
        exact ((I.biUnion fun i ↦ Finset.univ.filter fun x : Polynomial.degreeLT F (D + k) ↦
          x ∈ circulantKernel F D k m ⊓ circulantKernel F D k (f i)).card : ℝ)) := by
  classical
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) :=
    zero_lt_one.trans (by exact_mod_cast Fintype.one_lt_card (α := F))
  let q : ℝ := (Fintype.card F : ℝ)
  let V : α → Submodule F (Polynomial.degreeLT F (D + k)) :=
    fun i ↦ circulantKernel F D k m ⊓ circulantKernel F D k (f i)
  let S : Finset (Polynomial.degreeLT F (D + k)) := I.biUnion fun i ↦ Finset.univ.filter (· ∈ V i)
  let Z : Polynomial.degreeLT F (D + k) → ℝ := fun x ↦ ∑ i ∈ I, if x ∈ V i then (1 : ℝ) else 0
  have hZ_zero : ∀ x ∉ S, Z x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hmem ↦
      hx (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩⟩)
  have ht_bounds : (1 - d₁) * q ^ ((k : ℤ) - 1) ≤ (I.card : ℝ) ∧
      (I.card : ℝ) ≤ (1 + d₁) * q ^ ((k : ℤ) - 1) := by
    have hpow_eq : q ^ (k - 1) = q ^ ((k : ℤ) - 1) := by rw [← zpow_natCast]; congr 1; omega
    change |((I.card : ℝ) - q ^ (k - 1))| ≤ d₁ * q ^ (k - 1) at hI_card
    rw [hpow_eq, abs_le] at hI_card; constructor <;> linarith
  have hM₁_low : (1 - d₁) * q ^ ((D : ℤ) - 1) ≤ ∑ x ∈ S, Z x := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hZ_zero x hx]
    dsimp only [Z]; rw [Finset.sum_comm]
    have heach : ∀ i ∈ I, (∑ x : Polynomial.degreeLT F (D + k),
        if x ∈ V i then (1 : ℝ) else 0) = q ^ ((D : ℤ) - (k : ℤ)) := fun i hi ↦ by
      have hc := hV_card i hi
      rw [Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
      rwa [Fintype.card_eq_nat_card] at hc
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    calc (1 - d₁) * q ^ ((D : ℤ) - 1)
        = (1 - d₁) * q ^ ((k : ℤ) - 1) * q ^ ((D : ℤ) - (k : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ hq0.ne']; congr 2; omega
      _ ≤ (I.card : ℝ) * q ^ ((D : ℤ) - (k : ℤ)) :=
          mul_le_mul_of_nonneg_right ht_bounds.1 (zpow_nonneg hq0.le _)
  have hM₂_up : (∑ x ∈ S, Z x ^ 2) ≤ (2 + 3 * d₁ + d₁ ^ 2 + 2 * d₂) * q ^ ((D : ℤ) - 1) := by
    rw [Finset.sum_subset (Finset.subset_univ S)
      fun x _ hx ↦ by rw [hZ_zero x hx, zero_pow two_ne_zero]]
    exact sum_sq_overlap_le hm f hf I ht_bounds.2 hinj hV_card hharm
  have hcs : (∑ x ∈ S, Z x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, Z x ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) Z
  have hM₁_pos : 0 < (1 - d₁) * q ^ ((D : ℤ) - 1) := mul_pos (by linarith) (zpow_pos hq0 _)
  have hsq_low : ((1 - d₁) * q ^ ((D : ℤ) - 1)) ^ 2 ≤ (∑ x ∈ S, Z x) ^ 2 :=
    pow_le_pow_left₀ hM₁_pos.le hM₁_low 2
  change (1 - d₁) ^ 2 / (2 + 3 * d₁ + d₁ ^ 2 + 2 * d₂) * q ^ ((D : ℤ) - 1) ≤ (S.card : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hmul : (1 - d₁) ^ 2 * q ^ ((D : ℤ) - 1) * q ^ ((D : ℤ) - 1) ≤
      (S.card : ℝ) * ((2 + 3 * d₁ + d₁ ^ 2 + 2 * d₂) * q ^ ((D : ℤ) - 1)) := by
    calc (1 - d₁) ^ 2 * q ^ ((D : ℤ) - 1) * q ^ ((D : ℤ) - 1)
        = ((1 - d₁) * q ^ ((D : ℤ) - 1)) ^ 2 := by ring
      _ ≤ (S.card : ℝ) * ∑ x ∈ S, Z x ^ 2 := hsq_low.trans hcs
      _ ≤ (S.card : ℝ) * ((2 + 3 * d₁ + d₁ ^ 2 + 2 * d₂) * q ^ ((D : ℤ) - 1)) :=
          mul_le_mul_of_nonneg_left hM₂_up (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) (zpow_pos hq0 ((D : ℤ) - 1))
/-- Half-way theorem for packet-free covering sequences: every packet-free sequence of covering
families satisfies $|\mathcal{F}_n| \ge q_n^k + (\frac{1}{2} - \eta_n) q_n^{k-1}$ eventually along
$l$ for some $\eta_n \to 0$. -/
theorem packet_free_halfway {ι : Type*} {l : Filter ι} {F : ι → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] {k : ℕ} {D : ι → ℕ}
    {cF : ∀ n, Finset (F n)[X]} (hPF : IsPacketFreeSequence l F k D cF) :
    ∃ η : ι → ℝ, Filter.Tendsto η l (nhds 0) ∧
      ∀ᶠ n in l,
        (Fintype.card (F n) : ℝ) ^ k + (1 / 2 - η n) * (Fintype.card (F n) : ℝ) ^ (k - 1) ≤
          ((cF n).card : ℝ) := by
  obtain ⟨hk, _, hcov, _, ord, G, I, hI_lt, hexc, ⟨δ₁, hδ₁, hI_card⟩, hV, ⟨δ₂, hδ₂, hharm⟩⟩ := hPF
  let q : ι → ℝ := fun n ↦ (Fintype.card (F n) : ℝ)
  let d₁ : ι → ℝ := fun n ↦ max (δ₁ n) 0
  let d₂ : ι → ℝ := fun n ↦ max (δ₂ n) 0
  let e : ι → ℝ := fun n ↦ ((Finset.univ \ G n).card : ℝ) / (q n) ^ k
  let α : ι → ℝ := fun n ↦ (1 - d₁ n) ^ 2 / (2 + 3 * d₁ n + d₁ n ^ 2 + 2 * d₂ n)
  let η : ι → ℝ := fun n ↦ 1 / 2 - (1 - e n) * α n
  have hd₁_t : Filter.Tendsto d₁ l (nhds 0) := by
    simpa using hδ₁.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hd₂_t : Filter.Tendsto d₂ l (nhds 0) := by
    simpa using hδ₂.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hden_t : Filter.Tendsto (fun n ↦ 2 + 3 * d₁ n + d₁ n ^ 2 + 2 * d₂ n) l (nhds 2) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hd₁_t)
    simpa using (h1.add (hd₁_t.pow 2)).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hd₂_t)
  have hα_t : Filter.Tendsto α l (nhds (1 / 2)) :=
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd₁_t).pow 2 :
      Filter.Tendsto (fun n ↦ (1 - d₁ n) ^ 2) l (nhds 1)).div hden_t two_ne_zero
  have hη_t : Filter.Tendsto η l (nhds 0) := by
    rw [show (0 : ℝ) = 1 / 2 - (1 - 0) * (1 / 2) by norm_num]
    exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexc).mul hα_t)
  refine ⟨η, hη_t, ?_⟩
  filter_upwards [hcov, hI_card, hV, hharm,
    hd₁_t.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n ⟨hdeg_ne, hlon⟩ hIc hVn hhn hd₁n
  classical
  have hq0 : 0 < q n := zero_lt_one.trans (by
    change (1 : ℝ) < (Fintype.card (F n) : ℝ); exact_mod_cast Fintype.one_lt_card (α := F n))
  have hne_fam : ∀ f ∈ cF n, f ≠ 0 := fun f hf ↦ (hdeg_ne f hf).1
  have hdeg_fam : ∀ f ∈ cF n, f.natDegree ≤ D n := fun f hf ↦ (hdeg_ne f hf).2
  let K : Fin (cF n).card → Submodule (F n) (Polynomial.degreeLT (F n) (D n + k)) :=
    fun m ↦ circulantKernel (F n) (D n) k (ord n m).1
  let KSet : Fin (cF n).card → Finset (Polynomial.degreeLT (F n) (D n + k)) :=
    fun m ↦ Finset.univ.filter (· ∈ K m)
  let NewSet : Fin (cF n).card → Finset (Polynomial.degreeLT (F n) (D n + k)) :=
    fun m ↦ KSet m \ (Finset.univ.filter (· < m)).biUnion KSet
  have hKSet_card : ∀ m : Fin (cF n).card, ((KSet m).card : ℝ) = (q n) ^ (D n : ℤ) := fun m ↦ by
    dsimp only [KSet, K, q]
    rw [← Fintype.card_subtype, card_circulantKernel (F n) (k := k)
      (hne_fam _ (ord n m).2) (hdeg_fam _ (ord n m).2), Nat.cast_pow, zpow_natCast]
  have hunion_all : Finset.univ.biUnion NewSet = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hcov_u := (loneliness_lt_iff_biUnion_circulantKernel_eq_univ (F n) hdeg_fam).mp hlon
    obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp (hcov_u ▸ Set.mem_univ x)
    let m₁ : Fin (cF n).card := (ord n).symm ⟨f, hf⟩
    have hm₁ : x ∈ KSet m₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
      dsimp only [K, m₁]; rw [Equiv.apply_symm_apply]; exact hxf⟩
    let P := Finset.univ.filter fun m ↦ x ∈ KSet m
    have hP : P.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, hm₁⟩⟩
    refine ⟨P.min' hP, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.min'_mem P hP)).2, ?_⟩⟩
    rw [Finset.mem_biUnion]; rintro ⟨i, hi, hxi⟩
    exact lt_irrefl i ((Finset.mem_filter.mp hi).2.trans_le
      (Finset.min'_le P i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)))
  have hgood_bound : ∀ m ∈ G n,
      ((NewSet m).card : ℝ) ≤ (q n) ^ (D n : ℤ) - α n * (q n) ^ ((D n : ℤ) - 1) := fun m hm ↦ by
    let S_m := (I n m).biUnion fun i ↦ Finset.univ.filter fun x ↦ x ∈ K m ⊓ K i
    have hSm_sub : S_m ⊆ KSet m := fun x hx ↦ by
      obtain ⟨_, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxi).2.1⟩
    have hdisj : Disjoint (NewSet m) S_m := Finset.disjoint_left.mpr fun x hxNew hxS ↦ by
      obtain ⟨i, hiI, hxi⟩ := Finset.mem_biUnion.mp hxS
      exact (Finset.mem_sdiff.mp hxNew).2 (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI_lt n m i hiI⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxi).2.2⟩⟩)
    have hcard_add : ((NewSet m).card : ℝ) + (S_m.card : ℝ) ≤ ((KSet m).card : ℝ) := by
      have hnat : (NewSet m).card + S_m.card ≤ (KSet m).card :=
        Finset.card_union_of_disjoint hdisj ▸
          Finset.card_le_card (Finset.union_subset Finset.sdiff_subset hSm_sub)
      exact_mod_cast hnat
    have hSm_low : α n * (q n) ^ ((D n : ℤ) - 1) ≤ (S_m.card : ℝ) :=
      card_union_overlap_lower_bound hk (hdeg_fam _ (ord n m).2)
        (fun i ↦ (ord n i).1) (fun i ↦ hdeg_fam _ (ord n i).2) (I n m)
        (le_max_right _ _) hd₁n (le_max_right _ _)
        ((hIc m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0.le _)))
        (hVn m hm).1 (hVn m hm).2
        ((hhn m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0.le _)))
    rw [hKSet_card m] at hcard_add; linarith
  have hbad_bound : ∀ m ∈ Finset.univ \ G n, ((NewSet m).card : ℝ) ≤ (q n) ^ (D n : ℤ) :=
    fun m _ ↦ hKSet_card m ▸ Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  have htotal_cov : (q n) ^ ((D n : ℤ) + (k : ℤ)) ≤
      ∑ m : Fin (cF n).card, ((NewSet m).card : ℝ) := by
    have hnat : Fintype.card (Polynomial.degreeLT (F n) (D n + k)) ≤
        ∑ m : Fin (cF n).card, (NewSet m).card :=
      (show Finset.univ.card ≤ (Finset.univ.biUnion NewSet).card by rw [hunion_all]).trans
        Finset.card_biUnion_le
    have hreal : (Fintype.card (Polynomial.degreeLT (F n) (D n + k)) : ℝ) ≤
        ∑ m : Fin (cF n).card, ((NewSet m).card : ℝ) := mod_cast hnat
    rwa [card_degreeLT, Nat.cast_pow, ← zpow_natCast, Nat.cast_add] at hreal
  have hcard_part : ((Finset.univ \ G n).card : ℝ) + ((G n).card : ℝ) = ((cF n).card : ℝ) := by
    have hnat := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (G n))
    rw [Finset.card_univ, Fintype.card_fin] at hnat; exact_mod_cast hnat
  have hsum_split : (∑ m : Fin (cF n).card, ((NewSet m).card : ℝ)) ≤
      ((cF n).card : ℝ) * (q n) ^ (D n : ℤ) - ((G n).card : ℝ) * α n * (q n) ^ ((D n : ℤ) - 1) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (G n))]
    have h1 := Finset.sum_le_sum hbad_bound
    have h2 := Finset.sum_le_sum hgood_bound
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const,
      nsmul_eq_mul] at h2
    linarith [show ((Finset.univ \ G n).card : ℝ) * (q n) ^ (D n : ℤ) +
      ((G n).card : ℝ) * (q n) ^ (D n : ℤ) = ((cF n).card : ℝ) * (q n) ^ (D n : ℤ) by
      rw [← add_mul, hcard_part]]
  have hdiv : (q n) ^ k + ((G n).card : ℝ) * α n * (q n)⁻¹ ≤ ((cF n).card : ℝ) := by
    have hcomb := htotal_cov.trans hsum_split
    rw [show (q n) ^ ((D n : ℤ) + (k : ℤ)) = (q n) ^ k * (q n) ^ (D n : ℤ) by
        rw [zpow_add₀ hq0.ne', zpow_natCast, zpow_natCast, ← zpow_natCast (q n) (D n), mul_comm],
      show (q n) ^ ((D n : ℤ) - 1) = (q n)⁻¹ * (q n) ^ (D n : ℤ) by
        rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_neg_one, mul_comm]] at hcomb
    exact le_of_mul_le_mul_right (by linarith :
      ((q n) ^ k + ((G n).card : ℝ) * α n * (q n)⁻¹) * (q n) ^ (D n : ℤ) ≤
        ((cF n).card : ℝ) * (q n) ^ (D n : ℤ)) (zpow_pos hq0 (D n : ℤ))
  have hcF_low : (q n) ^ k ≤ ((cF n).card : ℝ) := by
    change (Fintype.card (F n) : ℝ) ^ k ≤ ((cF n).card : ℝ)
    exact_mod_cast (card_gt_pow_of_covering (F n) hk hne_fam hdeg_fam hlon).le
  have hG_low : (1 - e n) * (q n) ^ k ≤ ((G n).card : ℝ) := by
    linarith [div_mul_cancel₀ ((Finset.univ \ G n).card : ℝ) (pow_ne_zero k hq0.ne')]
  have hα_nonneg : 0 ≤ α n := by dsimp only [α, d₁, d₂]; positivity
  have hpow_pred : (q n) ^ k * (q n)⁻¹ = (q n) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    exact mul_inv_cancel_right₀ hq0.ne' _
  have hterm_low : (1 / 2 - η n) * (q n) ^ (k - 1) ≤ ((G n).card : ℝ) * α n * (q n)⁻¹ := by
    rw [show 1 / 2 - η n = (1 - e n) * α n by dsimp only [η]; ring, ← hpow_pred]
    calc (1 - e n) * α n * ((q n) ^ k * (q n)⁻¹)
        = ((1 - e n) * (q n) ^ k) * (α n * (q n)⁻¹) := by ring
      _ ≤ ((G n).card : ℝ) * (α n * (q n)⁻¹) :=
          mul_le_mul_of_nonneg_right hG_low (mul_nonneg hα_nonneg (inv_nonneg.mpr hq0.le))
      _ = ((G n).card : ℝ) * α n * (q n)⁻¹ := by ring
  change (q n) ^ k + (1 / 2 - η n) * (q n) ^ (k - 1) ≤ ((cF n).card : ℝ); linarith
/-- Quantitative $\varepsilon$-form of `packet_free_halfway`: for every packet-free sequence and
every $\varepsilon > 0$, $|\mathcal{F}_n| \ge q_n^k + (\frac{1}{2} - \varepsilon) q_n^{k-1}$
eventually along $l$. -/
theorem packet_free_halfway_eventually_of_pos {ι : Type*} {l : Filter ι} {F : ι → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] {k : ℕ} {D : ι → ℕ}
    {cF : ∀ n, Finset (F n)[X]} (hPF : IsPacketFreeSequence l F k D cF)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l,
      (Fintype.card (F n) : ℝ) ^ k + (1 / 2 - ε) * (Fintype.card (F n) : ℝ) ^ (k - 1) ≤
        ((cF n).card : ℝ) := by
  obtain ⟨η, hη, hev⟩ := packet_free_halfway hPF
  filter_upwards [hev, hη.eventually (Iio_mem_nhds hε)] with n hn hηn
  linarith [mul_le_mul_of_nonneg_right
    (by linarith [Set.mem_Iio.mp hηn] : 1 / 2 - ε ≤ 1 / 2 - η n)
    (by positivity : 0 ≤ (Fintype.card (F n) : ℝ) ^ (k - 1))]

/-! #### Prime-power specialization and explicit satisfiability witness -/

/-- Canonical finite field $\mathbb{F}_q$ of cardinality $q$ associated to a prime power $q$. -/
@[expose] def PrimePowField (q : {q : ℕ // IsPrimePow q}) : Type :=
  let h := (isPrimePow_nat_iff q.1).mp q.2
  @GaloisField h.choose ⟨h.choose_spec.choose_spec.1⟩ h.choose_spec.choose
/-- Field structure on `PrimePowField q`. -/
noncomputable instance instFieldPrimePowField (q : {q : ℕ // IsPrimePow q}) :
    Field (PrimePowField q) := by
  let h := (isPrimePow_nat_iff q.1).mp q.2
  have _ : Fact h.choose.Prime := ⟨h.choose_spec.choose_spec.1⟩
  change Field (GaloisField h.choose h.choose_spec.choose); infer_instance
/-- `Fintype` structure on `PrimePowField q`. -/
noncomputable instance instFintypePrimePowField (q : {q : ℕ // IsPrimePow q}) :
    Fintype (PrimePowField q) := by
  let h := (isPrimePow_nat_iff q.1).mp q.2
  have _ : Fact h.choose.Prime := ⟨h.choose_spec.choose_spec.1⟩
  change Fintype (GaloisField h.choose h.choose_spec.choose); exact Fintype.ofFinite _
/-- Cardinality $|\mathrm{PrimePowField}(q)| = q$ for every prime power $q$. -/
theorem card_primePowField (q : {q : ℕ // IsPrimePow q}) :
    Fintype.card (PrimePowField q) = q.1 := by
  let h := (isPrimePow_nat_iff q.1).mp q.2
  have _ : Fact h.choose.Prime := ⟨h.choose_spec.choose_spec.1⟩
  obtain ⟨_, hr, hpow⟩ := h.choose_spec.choose_spec
  rw [Fintype.card_eq_nat_card]
  change Nat.card (GaloisField h.choose h.choose_spec.choose) = q.1
  rw [GaloisField.card _ _ hr.ne', hpow]
/-- Divergence $|F_q| = q \to \infty$ along `Filter.atTop` on `{q : ℕ // IsPrimePow q}`. -/
theorem tendsto_card_primePowField :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦ Fintype.card (PrimePowField q))
      Filter.atTop Filter.atTop := by
  have : Nonempty {q : ℕ // IsPrimePow q} := ⟨⟨2, Nat.prime_two.isPrimePow⟩⟩
  rw [Filter.tendsto_atTop_atTop]; intro b
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes b
  exact ⟨⟨p, hp.isPrimePow⟩, fun q hq ↦ by rw [card_primePowField]; exact hp_ge.trans hq⟩
/-- Prime-power specialization of `IsPacketFreeSequence` along $q \to \infty$ over
`{q : ℕ // IsPrimePow q}`. -/
def IsPrimePowPacketFreeSequence (k : ℕ) (D : {q : ℕ // IsPrimePow q} → ℕ)
    (cF : ∀ q, Finset (PrimePowField q)[X]) : Prop :=
  IsPacketFreeSequence Filter.atTop PrimePowField k D cF
lemma IsPrimePowPacketFreeSequence_def (k : ℕ) (D : {q : ℕ // IsPrimePow q} → ℕ)
    (cF : ∀ q, Finset (PrimePowField q)[X]) :
    IsPrimePowPacketFreeSequence k D cF =
      IsPacketFreeSequence Filter.atTop PrimePowField k D cF := by rfl
/-- Prime-power specialization of `packet_free_halfway`: every packet-free sequence over prime
powers $q \to \infty$ satisfies $|\mathcal{F}_q| \ge q^k + (\frac{1}{2} - \eta_q) q^{k-1}$
eventually for some $\eta_q \to 0$. -/
theorem primePow_packet_free_halfway {k : ℕ} {D : {q : ℕ // IsPrimePow q} → ℕ}
    {cF : ∀ q, Finset (PrimePowField q)[X]} (hPF : IsPrimePowPacketFreeSequence k D cF) :
    ∃ η : {q : ℕ // IsPrimePow q} → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ᶠ q in Filter.atTop,
        (q.1 : ℝ) ^ k + (1 / 2 - η q) * (q.1 : ℝ) ^ (k - 1) ≤ ((cF q).card : ℝ) := by
  obtain ⟨η, hη, hev⟩ := packet_free_halfway hPF
  exact ⟨η, hη, hev.mono fun q hq ↦ by simpa [card_primePowField] using hq⟩
/-- Prime-power $\varepsilon$-form of `packet_free_halfway`: for every $\varepsilon > 0$,
$|\mathcal{F}_q| \ge q^k + (\frac{1}{2} - \varepsilon) q^{k-1}$ for all sufficiently large prime
powers $q$. -/
theorem primePow_packet_free_halfway_eventually_of_pos {k : ℕ} {D : {q : ℕ // IsPrimePow q} → ℕ}
    {cF : ∀ q, Finset (PrimePowField q)[X]}
    (hPF : IsPrimePowPacketFreeSequence k D cF) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in Filter.atTop,
      (q.1 : ℝ) ^ k + (1 / 2 - ε) * (q.1 : ℝ) ^ (k - 1) ≤ ((cF q).card : ℝ) :=
  (packet_free_halfway_eventually_of_pos hPF hε).mono fun q hq ↦ by
    simpa [card_primePowField] using hq
private lemma inf_circulantKernel_eq_bot_of_monic_ne {F : Type*} [Field F] {f₁ f₂ : F[X]}
    (hm₁ : f₁.Monic) (hd₁ : f₁.natDegree ≤ 1) (hm₂ : f₂.Monic) (hd₂ : f₂.natDegree ≤ 1)
    (hne : f₁ ≠ f₂) :
    circulantKernel F 1 1 f₁ ⊓ circulantKernel F 1 1 f₂ = ⊥ := by
  have hdeg_zero : ∀ {a : F[X]}, a ∈ Polynomial.degreeLT F 1 → a = Polynomial.C (a.coeff 0) :=
    fun {a} ha ↦ Polynomial.eq_C_of_natDegree_eq_zero (by
      by_contra hpos; have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at hpos
      have hlt := (Polynomial.natDegree_lt_iff_degree_lt ha_ne).mpr (Polynomial.mem_degreeLT.mp ha)
      omega)
  have hdisj : circulantBlock F 1 1 f₁ ⊓ circulantBlock F 1 1 f₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro g hg
    obtain ⟨hg₁_m, hg₂_m⟩ := Submodule.mem_inf.mp hg
    obtain ⟨a₁, ha₁, hg₁⟩ := (mem_circulantBlock_iff F).mp hg₁_m
    obtain ⟨a₂, ha₂, hg₂⟩ := (mem_circulantBlock_iff F).mp hg₂_m
    by_contra hg0
    have ha₁_eq := hdeg_zero ha₁
    have ha₂_eq := hdeg_zero ha₂
    have hc₁_ne : a₁.coeff 0 ≠ 0 := fun hc ↦ hg0 (Subtype.ext (by
      rw [hg₁, ha₁_eq, hc, Polynomial.C_0, mul_zero]; rfl))
    have heq_mul : f₁ * Polynomial.C (a₁.coeff 0) = f₂ * Polynomial.C (a₂.coeff 0) := by
      rw [← ha₁_eq, ← ha₂_eq, ← hg₁, ← hg₂]
    have hlead := congrArg Polynomial.leadingCoeff heq_mul
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hm₁.leadingCoeff,
      hm₂.leadingCoeff, one_mul, one_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_C]
      at hlead
    exact hne (mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hc₁_ne) (hlead ▸ heq_mul))
  have hsup_top : circulantBlock F 1 1 f₁ ⊔ circulantBlock F 1 1 f₂ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (circulantBlock F 1 1 f₁) (circulantBlock F 1 1 f₂)
    rw [hdisj, finrank_bot, add_zero, finrank_circulantBlock F hm₁.ne_zero hd₁,
      finrank_circulantBlock F hm₂.ne_zero hd₂] at hgrass
    rw [finrank_degreeLT]; omega
  rw [circulantKernel_def, circulantKernel_def, ← perpSubspace_sup, hsup_top, perpSubspace_top]
/-- Non-vacuity witness: for any sequence of finite fields $F_n$ with $|F_n| \to \infty$, the
standard monic covering families `standardMonicFamily (F n) 1` at $k = 1, D_n = 1$ (of size
$q_n + 1$) form a packet-free sequence. -/
theorem isPacketFreeSequence_standardMonicFamily_one {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    (hq_top : Filter.Tendsto (fun n ↦ Fintype.card (F n)) l Filter.atTop) :
    IsPacketFreeSequence l F 1 (fun _ ↦ 1) (fun n ↦ standardMonicFamily (F n) 1) := by
  let cF := fun n ↦ standardMonicFamily (F n) 1
  have hcard_cF : ∀ n, (cF n).card = Fintype.card (F n) + 1 := fun n ↦ by
    dsimp only [cF]
    rw [card_standardMonicFamily, projectiveThreshold_succ, projectiveThreshold_zero, pow_one]
    omega
  have hcF_pos : ∀ n, 0 < (cF n).card := fun n ↦ by rw [hcard_cF n]; omega
  refine ⟨le_rfl, hq_top, ?_, ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩, ?_⟩
  · refine Filter.Eventually.of_forall fun n ↦ ⟨fun f hf ↦ ?_,
      (loneliness_lt_zpow_neg_iff_le (F n) _ 1).mpr (loneliness_standardMonicFamily_le (F n) 1)⟩
    obtain ⟨hm, hd⟩ := mem_standardMonicFamily_iff.mp hf; exact ⟨hm.ne_zero, hd⟩
  · change ((cF n).card : ℝ) ≤ (Fintype.card (F n) : ℝ) ^ 1 + 1 * (Fintype.card (F n) : ℝ) ^ 0
    rw [hcard_cF n]; push_cast; linarith
  · let ord : ∀ n, Fin (cF n).card ≃ cF n := fun n ↦
      (Fin.castOrderIso (Fintype.card_coe (cF n)).symm).toEquiv.trans (Fintype.equivFin (cF n)).symm
    let z : ∀ n, Fin (cF n).card := fun n ↦ ⟨0, hcF_pos n⟩
    let G : ∀ n, Finset (Fin (cF n).card) := fun n ↦ Finset.univ.erase (z n)
    let I : ∀ n, Fin (cF n).card → Finset (Fin (cF n).card) :=
      fun n m ↦ if z n < m then {z n} else ∅
    refine ⟨ord, G, I, ?_, ?_, ?_, ?_, ?_⟩
    · intro n m i hi; dsimp only [I] at hi; split_ifs at hi with hzm <;>
        [rwa [Finset.mem_singleton.mp hi]; exact False.elim (Finset.notMem_empty i hi)]
    · have hexc_eq : (fun n ↦ ((Finset.univ \ G n).card : ℝ) / (Fintype.card (F n) : ℝ) ^ 1) =
          fun n ↦ ((Fintype.card (F n) : ℝ))⁻¹ := by
        ext n; have hsdiff : Finset.univ \ G n = {z n} := by ext m; simp [G, Finset.mem_erase]
        rw [hsdiff, Finset.card_singleton, Nat.cast_one, pow_one, one_div]
      rw [hexc_eq]; exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hq_top)
    · refine ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun n m hm ↦ ?_⟩
      have hzm : z n < m := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h0)
      rw [show I n m = {z n} by dsimp only [I]; rw [ite_eq_left hzm], Finset.card_singleton]; simp
    · refine Filter.Eventually.of_forall fun n m hm ↦ ?_
      have hne_z : m ≠ z n := (Finset.mem_erase.mp hm).1
      have hzm : z n < m := Nat.pos_of_ne_zero fun h0 ↦ hne_z (Fin.ext h0)
      rw [show I n m = {z n} by dsimp only [I]; rw [ite_eq_left hzm]]
      refine ⟨by simp, fun i hi ↦ ?_⟩
      rw [Finset.mem_singleton.mp hi, Module.card_eq_pow_finrank (K := F n)]
      obtain ⟨hm₁, hd₁⟩ := mem_standardMonicFamily_iff.mp (ord n m).2
      obtain ⟨hm₂, hd₂⟩ := mem_standardMonicFamily_iff.mp (ord n (z n)).2
      have hf_ne : (ord n m).1 ≠ (ord n (z n)).1 := fun heq ↦
        hne_z ((ord n).injective (Subtype.ext heq))
      rw [inf_circulantKernel_eq_bot_of_monic_ne hm₁ hd₁ hm₂ hd₂ hf_ne, finrank_bot]; simp
    · refine ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun n m _ ↦ ?_⟩
      have hcard_lt : (I n m).card < 2 := by dsimp only [I]; split_ifs <;> simp
      rw [harmfulPairs_of_card_lt_two hcard_lt]; simp
/-- Explicit prime-power packet-free covering sequence witness: `standardMonicFamily` at $k = 1$,
$D_q = 1$ over `{q : ℕ // IsPrimePow q}` with `Filter.atTop` is packet-free. -/
theorem isPrimePowPacketFreeSequence_standardMonicFamily_one :
    IsPrimePowPacketFreeSequence 1 (fun _ ↦ 1) (fun q ↦ standardMonicFamily (PrimePowField q) 1) :=
  isPacketFreeSequence_standardMonicFamily_one tendsto_card_primePowField

end PacketFree

end Papers.arxiv_2608_18818
