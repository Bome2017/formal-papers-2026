module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Order.PiLex
public import Papers.arxiv_2609_37578.InnerPID
public import Papers.arxiv_2609_37578.MultipermBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multipermutation Residual Amplification and Inner Deletion Syndromes

Formalizes Sections 5.2–5.4 of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- Residual graph amplification (§5.2): `mpConfusabilityGraph`, `isMPCode_iff_isIndepSet`,
  `mpResidualGraph`, `mpResidualGraph_degree_le`, `multiPermLexRankEquiv`, `multiPermLexRank`,
  `multiPermLexRank_injective`, `residualAmpK`, `residualAmpSyndrome`,
  `residualAmpSyndrome_corrects`, `residualAmpSyndrome_card_lt`, `residualAmpDecode`,
  `residualAmpDecode_eq_some` (`mp:lem:residual-amplification`).
- Inner SID syndrome (§5.3): `mpSignature`, `mpVTSyndrome`, `mpVTSyndrome_single_sid_unique`,
  `card_mpSID_residual_parents_le`, `mpInnerSIDL`, `mpInnerSIDSyndrome`, `mpInnerSIDSpaceCard`,
  `card_mpInnerSIDCodomain`, `mpInnerSIDSyndrome_fiber_corrects`, `mpInnerSIDSpaceCard_lt`
  (`mp:lem:sid-residual-list`, `mp:thm:sid-inner`).
- Profile-sensitive and lifted inner PID syndromes (§5.4): `mpBasePIDMod2`, `MPBasePIDRange`,
  `card_mpBasePIDRange`, `mpBasePIDSyndrome`, `mpBasePIDSyndrome_single_pid_unique`,
  `mpBasePIDSyndrome_fiber_corrects_one`, `card_mpPID_residual_parents_le`, `mpInnerPIDDirectL`,
  `mpInnerPIDDirectSyndrome`, `mpInnerPIDDirectSpaceCard`, `card_mpInnerPIDDirectCodomain`,
  `mpInnerPIDDirectSyndrome_fiber_corrects`, `mpInnerPIDDirectSpaceCard_lt`,
  `mpInnerPIDLiftSyndrome`, `mpInnerPIDLiftSyndrome_fiber_corrects`
  (`mp:lem:one-pid-base`, `mp:lem:pid-residual-list`, `mp:thm:pid-inner-direct`).

## Source correspondence

- `main_paper/multipermutation.tex` (`mp:lem:residual-amplification`, `mp:lem:sid-residual-list`,
  `mp:thm:sid-inner`, `mp:eq:pid-base-syndrome`, `mp:lem:one-pid-base`,
  `mp:lem:pid-residual-list`, `mp:thm:pid-inner-direct`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

/-! ### 5. Residual Graph Amplification (`mp:lem:residual-amplification`, §5.2) -/

/-- Exact-$t$ multipermutation confusability graph on $\mathcal{M}(\boldsymbol m)$ under model
`model`. -/
def mpConfusabilityGraph {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t : ℕ) :
    SimpleGraph (MultiPerm m) where
  Adj x y := x ≠ y ∧ ¬ Disjoint (mpDescendantsExact model t x.1) (mpDescendantsExact model t y.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma mpConfusabilityGraph_adj {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t : ℕ)
    (x y : MultiPerm m) :
    (mpConfusabilityGraph model m t).Adj x y ↔
      x ≠ y ∧ ¬ Disjoint (mpDescendantsExact model t x.1) (mpDescendantsExact model t y.1) :=
  Iff.rfl

instance instDecidableRelMPConfusabilityGraph {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ)
    (t : ℕ) : DecidableRel (mpConfusabilityGraph model m t).Adj := fun x y ↦ by
  unfold mpConfusabilityGraph; infer_instance

/-- For $t \le n$, up-to-$t$ multipermutation codes are precisely independent sets in
`mpConfusabilityGraph`. -/
theorem isMPCode_iff_isIndepSet {k : ℕ} (model : MPDelModel) {m : Fin k → ℕ} {t : ℕ}
    (ht : t ≤ profileLen m) (C : Finset (MultiPerm m)) :
    IsMPCode model m t C ↔ (mpConfusabilityGraph model m t).IsIndepSet (C : Set (MultiPerm m)) := by
  have hred : ∀ x y : MultiPerm m,
      (∃ w, w ∈ mpDescendantsLe model t x.1 ∧ w ∈ mpDescendantsLe model t y.1) ↔
        ∃ w, w ∈ mpDescendantsExact model t x.1 ∧ w ∈ mpDescendantsExact model t y.1 := fun x y ↦ by
    cases model
    · exact mp_exists_common_sidDescendantLe_iff_exact ht x.1 y.1
    · exact mp_exists_common_pidDescendantLe_iff_exact ht x.1 y.1
  simp only [isMPCode_iff, SimpleGraph.IsIndepSet, Set.Pairwise, mpConfusabilityGraph_adj,
    Finset.not_disjoint_iff]
  refine forall₅_congr fun x _ y _ hne ↦ ?_
  rw [Finset.disjoint_iff_ne]
  exact ⟨fun h ⟨_, w, hwx, hwy⟩ ↦
      let ⟨z, hzx, hzy⟩ := (hred x y).mpr ⟨w, hwx, hwy⟩
      h z hzx z hzy rfl,
    fun h w hwx z hzy hwz ↦ by
      subst hwz
      obtain ⟨u, hux, huy⟩ := (hred x y).mp ⟨w, hwx, hzy⟩
      exact h ⟨hne, u, hux, huy⟩⟩

/-- Residual confusability graph induced by `mpConfusabilityGraph` on a fiber $b^{-1}(\beta)$. -/
def mpResidualGraph {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t : ℕ)
    {B : Type*} (b : MultiPerm m → B) (β : B) :
    SimpleGraph { x : MultiPerm m // b x = β } :=
  (mpConfusabilityGraph model m t).comap Subtype.val

lemma mpResidualGraph_adj {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t : ℕ)
    {B : Type*} (b : MultiPerm m → B) (β : B)
    (x y : { x : MultiPerm m // b x = β }) :
    (mpResidualGraph model m t b β).Adj x y ↔
      (mpConfusabilityGraph model m t).Adj x.1 y.1 := Iff.rfl

instance instDecidableRelMPResidualGraph {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t : ℕ)
    {B : Type*} (b : MultiPerm m → B) (β : B) :
    DecidableRel (mpResidualGraph model m t b β).Adj := fun x y ↦ by
  unfold mpResidualGraph; infer_instance

/-- Maximum degree of `mpResidualGraph` is at most $\binom{n}{t} L$ whenever every exact-$t$ output
has at most $L$ parents in the $b$-fiber. -/
theorem mpResidualGraph_degree_le {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t L : ℕ)
    {B : Type*} [DecidableEq B] (b : MultiPerm m → B) (β : B)
    (hL : ∀ y : MPDelOutput k model,
      (Finset.univ.filter fun x : MultiPerm m ↦
        y ∈ mpDescendantsExact model t x.1 ∧ b x = β).card ≤ L)
    (x : { x : MultiPerm m // b x = β }) :
    (mpResidualGraph model m t b β).degree x ≤ (profileLen m).choose t * L := by
  rw [SimpleGraph.degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
  refine (mpCard_le_mul_of_cover (T := mpDescendantsExact model t x.1.1)
    (f := fun y ↦ Finset.univ.filter fun z : MultiPerm m ↦
      y ∈ mpDescendantsExact model t z.1 ∧ b z = β)
    (fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hadj := (SimpleGraph.mem_neighborFinset (mpResidualGraph model m t b β) x y).mp hy
      obtain ⟨w, hwx, hwy⟩ := Finset.not_disjoint_iff.mp hadj.2
      exact Finset.mem_biUnion.mpr ⟨w, hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, y.2⟩⟩)
    (fun y _ ↦ hL y)).trans (Nat.mul_le_mul_right L (card_mpDescendantsExact_le _ _ _))

/-- Zero-based lexicographic ranking bijection on $\mathcal{M}(\boldsymbol m)$ induced by
`Pi.Lex` on `Fin (profileLen m) → Fin k`. -/
noncomputable def multiPermLexRankEquiv {k : ℕ} (m : Fin k → ℕ) :
    MultiPerm m ≃ Fin (Fintype.card (MultiPerm m)) :=
  let emb : MultiPerm m ↪ Lex (Fin (profileLen m) → Fin k) :=
    ⟨fun x ↦ toLex x.1, fun _ _ h ↦ Subtype.ext (toLex.injective h)⟩
  let S : Finset (Lex (Fin (profileLen m) → Fin k)) := Finset.univ.map emb
  have hcard : S.card = Fintype.card (MultiPerm m) := by
    rw [Finset.card_map, Finset.card_univ]
  { toFun := fun x ↦
      (S.orderIsoOfFin hcard).symm ⟨toLex x.1, Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
    invFun := fun r ↦
      let l := S.orderEmbOfFin hcard r
      have hl : l ∈ S := Finset.orderEmbOfFin_mem S hcard r
      ⟨ofLex l, fun a ↦ by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hl
        have heq : ofLex l = y.1 := by rw [← hy]; rfl
        rw [heq]; exact y.2 a⟩
    left_inv := fun x ↦ Subtype.ext <| by
      change ofLex (S.orderEmbOfFin hcard ((S.orderIsoOfFin hcard).symm
        ⟨toLex x.1, Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩)) = x.1
      rw [mpOrderEmbOfFin_symm_apply S hcard _]; rfl
    right_inv := fun r ↦ (S.orderIsoOfFin hcard).symm_apply_eq.mpr <| Subtype.ext rfl }

/-- Zero-based lexicographic rank $c_0(x) \in \{0, \ldots, |\mathcal{M}(\boldsymbol m)| - 1\}$ of
$x \in \mathcal{M}(\boldsymbol m)$. -/
noncomputable def multiPermLexRank {k : ℕ} (m : Fin k → ℕ) (x : MultiPerm m) :
    Fin (Fintype.card (MultiPerm m)) :=
  multiPermLexRankEquiv m x

/-- `multiPermLexRank` is injective on $\mathcal{M}(\boldsymbol m)$. -/
theorem multiPermLexRank_injective {k : ℕ} (m : Fin k → ℕ) :
    Function.Injective (multiPermLexRank m) :=
  (multiPermLexRankEquiv m).injective

/-- Residual degree parameter $K = \max\{n, \binom{n}{t} L\}$ (`mp:lem:residual-amplification`). -/
def residualAmpK (n t L : ℕ) : ℕ :=
  max n (n.choose t * L)

lemma residualAmpK_def (n t L : ℕ) : residualAmpK n t L = max n (n.choose t * L) := rfl

instance instNeZeroTwoStageQ1 (K : ℕ) : NeZero (twoStageQ1 K) :=
  ⟨(twoStageQ1_prime K).ne_zero⟩

/-- Two-stage residual-amplified syndrome $\mathsf{K}_{b,t}(x) = (b(x), c_2(x))$
(`mp:lem:residual-amplification`). -/
noncomputable def residualAmpSyndrome {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t L : ℕ)
    {B : Type*} [DecidableEq B] (b : MultiPerm m → B) (x : MultiPerm m) :
    B × ZMod (twoStageQ1 (residualAmpK (profileLen m) t L)) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t L)) :=
  let c2 := twoStageFingerprintColor (mpResidualGraph model m t b (b x))
    (fun z ↦ multiPermLexRank m z.1) (profileLen m) (residualAmpK (profileLen m) t L) ⟨x, rfl⟩
  (b x, c2.1, c2.2)

private lemma residualAmp_c2_eq {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t L : ℕ)
    {B : Type*} [DecidableEq B] (b : MultiPerm m → B) {β₁ β₂ : B} (hβ : β₂ = β₁)
    {x y : MultiPerm m} (hx : b x = β₁) (hy : b y = β₂)
    (hc : twoStageFingerprintColor (mpResidualGraph model m t b β₁)
        (fun z ↦ multiPermLexRank m z.1) (profileLen m) (residualAmpK (profileLen m) t L) ⟨x, hx⟩ =
      twoStageFingerprintColor (mpResidualGraph model m t b β₂)
        (fun z ↦ multiPermLexRank m z.1) (profileLen m) (residualAmpK (profileLen m) t L) ⟨y, hy⟩) :
    twoStageFingerprintColor (mpResidualGraph model m t b β₁)
        (fun z ↦ multiPermLexRank m z.1) (profileLen m) (residualAmpK (profileLen m) t L) ⟨x, hx⟩ =
      twoStageFingerprintColor (mpResidualGraph model m t b β₁)
        (fun z ↦ multiPermLexRank m z.1) (profileLen m) (residualAmpK (profileLen m) t L)
        ⟨y, hy.trans hβ⟩ := by
  subst hβ; exact hc

/-- **Residual Graph Amplification (Correction)** (`mp:lem:residual-amplification`):
for $1 \le n$ and $t \le n$, if every $b$-fiber has at most $L$ exact-$t$ parents per output, then
every syndrome class of $\mathsf{K}_{b,t}$ corrects up to $t$ `model`-deletions. -/
theorem residualAmpSyndrome_corrects {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) {t L : ℕ}
    (hn : 1 ≤ profileLen m) (ht : t ≤ profileLen m)
    {B : Type*} [DecidableEq B] (b : MultiPerm m → B)
    (hL : ∀ (β : B) (y : MPDelOutput k model),
      (Finset.univ.filter fun x : MultiPerm m ↦
        y ∈ mpDescendantsExact model t x.1 ∧ b x = β).card ≤ L)
    (γ : B × ZMod (twoStageQ1 (residualAmpK (profileLen m) t L)) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t L))) :
    IsMPCode model m t
      (Finset.univ.filter fun x : MultiPerm m ↦ residualAmpSyndrome model m t L b x = γ) := by
  rw [isMPCode_iff_isIndepSet model ht]
  intro x hx y hy _ hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have heq : residualAmpSyndrome model m t L b x = residualAmpSyndrome model m t L b y :=
    hx.trans hy.symm
  have hβ : b y = b x := (congrArg Prod.fst heq).symm
  have hc : twoStageFingerprintColor (mpResidualGraph model m t b (b x))
        (fun z ↦ multiPermLexRank m z.1) (profileLen m)
        (residualAmpK (profileLen m) t L) ⟨x, rfl⟩ =
      twoStageFingerprintColor (mpResidualGraph model m t b (b y))
        (fun z ↦ multiPermLexRank m z.1) (profileLen m)
        (residualAmpK (profileLen m) t L) ⟨y, rfl⟩ :=
    Prod.ext (congrArg (fun p ↦ p.2.1) heq) (congrArg (fun p ↦ p.2.2) heq)
  exact twoStageFingerprintColor_proper (mpResidualGraph model m t b (b x))
    (c0 := fun z ↦ multiPermLexRank m z.1) (n := profileLen m)
    (K := residualAmpK (profileLen m) t L)
    hn (le_max_left _ _) (card_multiPerm_le_factorial m)
    (fun z ↦ (mpResidualGraph_degree_le model m t L b (b x) (hL (b x)) z).trans (le_max_right _ _))
    (fun u v huv hrank ↦ huv.1 (multiPermLexRank_injective m hrank))
    ⟨x, rfl⟩ ⟨y, hβ⟩ hadj (residualAmp_c2_eq model m t L b hβ rfl rfl hc)

/-- **Residual Graph Amplification (Range Size)** (`mp:lem:residual-amplification`,
`mp:eq:generic-range`): the ambient range satisfies $|\mathcal{S}| < 64 M_0 K^2$. -/
theorem residualAmpSyndrome_card_lt {B : Type*} [Fintype B] {M₀ n t L : ℕ}
    (hB : Fintype.card B ≤ M₀) (hM₀ : 1 ≤ M₀) (hK : 1 ≤ residualAmpK n t L) :
    Fintype.card (B × ZMod (twoStageQ1 (residualAmpK n t L)) ×
        ZMod (twoStageQ1 (residualAmpK n t L))) <
      64 * M₀ * (residualAmpK n t L) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
  calc Fintype.card B * (twoStageQ1 (residualAmpK n t L) * twoStageQ1 (residualAmpK n t L))
      = Fintype.card B * (twoStageQ1 (residualAmpK n t L)) ^ 2 := by ring
    _ ≤ M₀ * (twoStageQ1 (residualAmpK n t L)) ^ 2 := Nat.mul_le_mul_right _ hB
    _ < M₀ * (64 * (residualAmpK n t L) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left (twoStageQ1_sq_lt hK) (by omega)
    _ = 64 * M₀ * (residualAmpK n t L) ^ 2 := by ring

/-- Explicit decoder for `residualAmpSyndrome`: scans $\mathcal{M}(\boldsymbol m)$ in lexicographic
order and returns the unique exact-$s$ parent matching syndrome $\gamma$. -/
noncomputable def residualAmpDecode {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) (t L s : ℕ)
    {B : Type*} [DecidableEq B] (b : MultiPerm m → B) (y : MPDelOutput k model)
    (γ : B × ZMod (twoStageQ1 (residualAmpK (profileLen m) t L)) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t L))) :
    Option (MultiPerm m) :=
  ((List.finRange (Fintype.card (MultiPerm m))).map (multiPermLexRankEquiv m).symm).find? fun x ↦
    decide (y ∈ mpDescendantsExact model s x.1 ∧ residualAmpSyndrome model m t L b x = γ)

/-- Correctness of `residualAmpDecode` (`mp:lem:residual-amplification`): for $1 \le n$ and
$s \le t \le n$, decoding any exact-$s$ descendant of $x$ with syndrome $\mathsf{K}_{b,t}(x)$
uniquely recovers $x$. -/
theorem residualAmpDecode_eq_some {k : ℕ} (model : MPDelModel) (m : Fin k → ℕ) {t L s : ℕ}
    (hn : 1 ≤ profileLen m) (ht : t ≤ profileLen m) (hs : s ≤ t)
    {B : Type*} [DecidableEq B] (b : MultiPerm m → B)
    (hL : ∀ (β : B) (y : MPDelOutput k model),
      (Finset.univ.filter fun x : MultiPerm m ↦
        y ∈ mpDescendantsExact model t x.1 ∧ b x = β).card ≤ L)
    (x : MultiPerm m) {y : MPDelOutput k model} (hy : y ∈ mpDescendantsExact model s x.1) :
    residualAmpDecode model m t L s b y (residualAmpSyndrome model m t L b x) = some x := by
  let Lx := (List.finRange (Fintype.card (MultiPerm m))).map (multiPermLexRankEquiv m).symm
  let P : MultiPerm m → Bool := fun z ↦
    decide (y ∈ mpDescendantsExact model s z.1 ∧
      residualAmpSyndrome model m t L b z = residualAmpSyndrome model m t L b x)
  have hisSome : (Lx.find? P).isSome = true :=
    List.find?_isSome.mpr ⟨x, List.mem_map.mpr ⟨multiPermLexRankEquiv m x, List.mem_finRange _,
      (multiPermLexRankEquiv m).symm_apply_apply x⟩, by simp [P, hy]⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hisSome
  have hzp : y ∈ mpDescendantsExact model s z.1 ∧
      residualAmpSyndrome model m t L b z = residualAmpSyndrome model m t L b x := by
    simpa [P] using List.find?_some hz
  have hz_eq : z = x := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (residualAmpSyndrome_corrects model m hn ht b hL (residualAmpSyndrome model m t L b x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzp.2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne)
      (mpDescendantsExact_mem_mpDescendantsLe model hs hzp.1)
      (mpDescendantsExact_mem_mpDescendantsLe model hs hy)
  simpa [residualAmpDecode, Lx, P, hz_eq] using hz

/-! ### 6. Inner Syndromes for Multipermutation SIDs (§5.3) -/

/-- Non-decreasing binary signature $\alpha(u) \in \{0, 1\}^{n-1}$ of a multipermutation word,
with $\alpha(u)_i = \mathbf{1}\{u_i \le u_{i+1}\}$. -/
def mpSignature {k n : ℕ} (u : Fin n → Fin k) : Fin (n - 1) → ZMod 2 :=
  fun i ↦ if u ⟨i.val, by omega⟩ ≤ u ⟨i.val + 1, by omega⟩ then 1 else 0

/-- Modulo-$n$ Varshamov–Tenengolts syndrome
$\mathrm{VT}_n(u) = \sum_{i=1}^{n-1} i \alpha(u)_i \pmod n$ on multipermutation words. -/
def mpVTSyndrome {k n : ℕ} (u : Fin n → Fin k) : ZMod n :=
  vtSyndromeMod n (mpSignature u)

private def delOneVec {α : Type*} {m : ℕ} (u : Fin (m + 1) → α) (p : Fin (m + 1)) : Fin m → α :=
  fun i ↦ u (p.succAbove i)

private lemma val_succAbove_lt {m : ℕ} {a : Fin (m + 1)} {r : Fin m} (h : r.val < a.val) :
    (a.succAbove r).val = r.val := by
  rw [Fin.succAbove_of_castSucc_lt a r (Fin.lt_def.mpr h), Fin.val_castSucc]

private lemma val_succAbove_ge {m : ℕ} {a : Fin (m + 1)} {r : Fin m} (h : a.val ≤ r.val) :
    (a.succAbove r).val = r.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc a r (Fin.le_def.mpr h), Fin.val_succ]

private lemma mpDelSID_singleton {k m : ℕ} (u : Fin (m + 1) → Fin k) (p : Fin (m + 1)) :
    mpDelSID {p} u = List.ofFn (delOneVec u p) := by
  have hpc : ({p}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hm : i < m := by simpa using hi₂
  have h1 : i < m + 1 - ({p} : Finset (Fin (m + 1))).card := by rw [Finset.card_singleton]; omega
  simp only [mpDelSID_def, delSIDList_def, List.getElem_ofFn, delSID_apply, delOneVec]
  rw [mpOrderEmbOfFin_cast ({p}ᶜ : Finset (Fin (m + 1)))
    (by rw [Finset.card_compl, Fintype.card_fin]) hpc ⟨i, h1⟩ ⟨i, hm⟩ rfl,
    Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb p]; rfl

private lemma mem_mpSIDDescendantsExact_one_iff {k m : ℕ} (u : Fin (m + 1) → Fin k)
    (w : List (Fin k)) :
    w ∈ mpSIDDescendantsExact 1 u ↔ ∃ p : Fin (m + 1), List.ofFn (delOneVec u p) = w := by
  rw [mem_mpSIDDescendantsExact_iff]
  exact ⟨fun ⟨I, hI, h⟩ ↦ let ⟨p, hp⟩ := Finset.card_eq_one.mp hI
      ⟨p, (mpDelSID_singleton u p).symm.trans (hp ▸ h)⟩,
    fun ⟨p, h⟩ ↦ ⟨{p}, Finset.card_singleton p, (mpDelSID_singleton u p).trans h⟩⟩

private lemma exists_deleteAt_mpSignature_delOneVec {k m : ℕ} (u : Fin (m + 2) → Fin k)
    (p : Fin (m + 2)) :
    ∃ d : Fin (m + 1), mpSignature (delOneVec u p) = TauCeti.deleteAt (mpSignature u) d := by
  have hcommon : ∀ (d : Fin (m + 1)) (i : Fin m),
      (i.val < d.val → i.val + 1 < p.val) → (d.val ≤ i.val → p.val ≤ i.val) →
      mpSignature (delOneVec u p) i = TauCeti.deleteAt (mpSignature u) d i := fun d i hlt hge ↦ by
    rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, mpSignature, mpSignature]
    rcases lt_or_ge i.val d.val with hi | hi
    · have := hlt hi; have hdi := val_succAbove_lt hi
      have h1 : p.succAbove ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ :=
        Fin.ext (val_succAbove_lt (by dsimp; omega))
      have h2 : p.succAbove ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (val_succAbove_lt (by dsimp; omega))
      simp only [delOneVec, h1, h2, hdi]
    · have := hge hi; have hdi := val_succAbove_ge hi
      have h1 : p.succAbove ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (val_succAbove_ge (by dsimp; omega))
      have h2 : p.succAbove ⟨i.val + 1, by omega⟩ = ⟨i.val + 2, by omega⟩ :=
        Fin.ext (val_succAbove_ge (by dsimp; omega))
      simp only [delOneVec, h1, h2, hdi]
  by_cases hp0 : p.val = 0
  · exact ⟨⟨0, by omega⟩, funext fun i ↦ hcommon _ i (by dsimp; omega) (by dsimp; omega)⟩
  · by_cases hplast : p.val = m + 1
    · exact ⟨⟨m, by omega⟩, funext fun i ↦ hcommon _ i (by dsimp; omega) (by dsimp; omega)⟩
    · let a0 : Fin (m + 2) := ⟨p.val - 1, by omega⟩
      let a2 : Fin (m + 2) := ⟨p.val + 1, by omega⟩
      have hor : (u a0 ≤ u p ↔ u a0 ≤ u a2) ∨ (u p ≤ u a2 ↔ u a0 ≤ u a2) := by
        by_cases h3 : u a0 ≤ u a2 <;> by_cases h1 : u a0 ≤ u p
        · exact Or.inl (iff_of_true h1 h3)
        · exact Or.inr (iff_of_true ((le_of_not_ge h1).trans h3) h3)
        · exact Or.inr (iff_of_false (fun h2 ↦ h3 (h1.trans h2)) h3)
        · exact Or.inl (iff_of_false h1 h3)
      have hstep : ∀ (d : Fin (m + 1)) (hd : d.val = p.val ∨ d.val = p.val - 1)
          (hm : u ⟨(d.succAbove ⟨p.val - 1, by omega⟩).val, by omega⟩ ≤
                u ⟨(d.succAbove ⟨p.val - 1, by omega⟩).val + 1, by omega⟩ ↔ u a0 ≤ u a2),
          mpSignature (delOneVec u p) = TauCeti.deleteAt (mpSignature u) d := fun d hd hm ↦
        funext fun i ↦ by
          by_cases hi : i.val = p.val - 1
          · have hieq : i = ⟨p.val - 1, by omega⟩ := Fin.ext hi
            rw [hieq, TauCeti.deleteAt_apply, Fin.deleteIdx_succ, mpSignature, mpSignature]
            have h1 : p.succAbove ⟨p.val - 1, by omega⟩ = a0 :=
              Fin.ext (val_succAbove_lt (by dsimp; omega))
            have h2 : p.succAbove ⟨p.val - 1 + 1, by omega⟩ = a2 :=
              Fin.ext (by rw [val_succAbove_ge (by dsimp; omega)]; dsimp [a2]; omega)
            simp only [delOneVec, h1, h2, hm]
          · exact hcommon d i (by omega) (by omega)
      rcases hor with hmatch | hmatch
      · refine ⟨⟨p.val, by omega⟩, hstep ⟨p.val, by omega⟩ (Or.inl rfl) ?_⟩
        have hdi : ((⟨p.val, by omega⟩ : Fin (m + 1)).succAbove ⟨p.val - 1, by omega⟩).val =
            p.val - 1 := val_succAbove_lt (by dsimp; omega)
        have ha0 : (⟨((⟨p.val, by omega⟩ : Fin (m + 1)).succAbove ⟨p.val - 1, by omega⟩).val,
            by omega⟩ : Fin (m + 2)) = a0 := Fin.ext hdi
        have hap : (⟨((⟨p.val, by omega⟩ : Fin (m + 1)).succAbove ⟨p.val - 1, by omega⟩).val + 1,
            by omega⟩ : Fin (m + 2)) = p := Fin.ext (by dsimp only; omega)
        rwa [ha0, hap]
      · refine ⟨⟨p.val - 1, by omega⟩, hstep ⟨p.val - 1, by omega⟩ (Or.inr rfl) ?_⟩
        have hdi : ((⟨p.val - 1, by omega⟩ : Fin (m + 1)).succAbove ⟨p.val - 1, by omega⟩).val =
            p.val := by rw [val_succAbove_ge (by dsimp; omega)]; dsimp; omega
        have hap : (⟨((⟨p.val - 1, by omega⟩ : Fin (m + 1)).succAbove
            ⟨p.val - 1, by omega⟩).val, by omega⟩ : Fin (m + 2)) = p := Fin.ext hdi
        have ha2 : (⟨((⟨p.val - 1, by omega⟩ : Fin (m + 1)).succAbove
            ⟨p.val - 1, by omega⟩).val + 1, by omega⟩ : Fin (m + 2)) = a2 :=
          Fin.ext (by dsimp only [a2]; omega)
        rwa [hap, ha2]

private lemma eq_of_delOneVec_eq_of_mpSignature_eq_of_lt {k m : ℕ}
    {x y : Fin (m + 1) → Fin k} {p q : Fin (m + 1)} (hpq : p < q)
    (hdel : delOneVec x p = delOneVec y q) (hval : x p = y q)
    (hsig : mpSignature x = mpSignature y) : x = y := by
  let w : Fin m → Fin k := delOneVec x p; let a : Fin k := x p
  have hp_lt_q : p.val < q.val := hpq; have hqm : q.val ≤ m := Nat.lt_succ_iff.mp q.isLt
  have hsig' : ∀ j : ℕ, (hj : j + 1 < m + 1) →
      (x ⟨j, by omega⟩ ≤ x ⟨j + 1, hj⟩ ↔ y ⟨j, by omega⟩ ≤ y ⟨j + 1, hj⟩) := fun j hj ↦ by
    have h := congrFun hsig ⟨j, by omega⟩; simp only [mpSignature] at h
    by_cases h1 : x ⟨j, by omega⟩ ≤ x ⟨j + 1, hj⟩ <;>
      by_cases h2 : y ⟨j, by omega⟩ ≤ y ⟨j + 1, hj⟩ <;> simp [h1, h2] at h ⊢
  have hx_ge : ∀ j : ℕ, p.val ≤ j → (hj : j < m) → x ⟨j + 1, by omega⟩ = w ⟨j, hj⟩ :=
    fun j hpj hj ↦ congrArg x (Fin.ext (val_succAbove_ge (a := p) (r := ⟨j, hj⟩) hpj)).symm
  have hy_lt : ∀ j : ℕ, (hj : j < q.val) → y ⟨j, by omega⟩ = w ⟨j, by omega⟩ := fun j hj ↦
    (congrArg y (Fin.ext (val_succAbove_lt (a := q) (r := ⟨j, by omega⟩) hj)).symm).trans
      (congrFun hdel.symm ⟨j, by omega⟩)
  have hchain : ∀ (R : Fin k → Fin k → Prop),
      (∀ j : ℕ, (hj : j + 1 < m + 1) →
        (R (x ⟨j, by omega⟩) (x ⟨j + 1, hj⟩) ↔ R (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩))) →
      R a (w ⟨p.val, by omega⟩) →
      (∀ j : ℕ, p.val ≤ j → (hj : j + 1 < q.val) → R (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩)) ∧
        R (w ⟨q.val - 1, by omega⟩) a := fun R hR h0 ↦ by
    have hstep : ∀ j : ℕ, p.val ≤ j → (hj : j + 1 < q.val) →
        R (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩) := by
      intro j hpj; induction j, hpj using Nat.le_induction with
      | base =>
        intro hj
        have hy0 := (hR p.val (by omega)).mp (by
          rw [show (⟨p.val, by omega⟩ : Fin (m + 1)) = p from Fin.ext rfl,
            hx_ge p.val le_rfl (by omega)]; exact h0)
        rwa [hy_lt p.val hp_lt_q, hy_lt (p.val + 1) hj] at hy0
      | succ j hpj ih =>
        intro hj
        have h1 := (hR (j + 1) (by omega)).mp
          (by rw [hx_ge j hpj (by omega), hx_ge (j + 1) (by omega) (by omega)]; exact ih (by omega))
        rwa [hy_lt (j + 1) (by omega), hy_lt (j + 2) hj] at h1
    refine ⟨hstep, ?_⟩
    have hxl : R (x ⟨q.val - 1, by omega⟩) (x ⟨q.val - 1 + 1, by omega⟩) := by
      by_cases h1 : p.val + 1 = q.val
      · rw [show (⟨q.val - 1, by omega⟩ : Fin (m + 1)) = p from Fin.ext (by dsimp; omega),
          show (⟨q.val - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨p.val + 1, by omega⟩ from
            Fin.ext (by dsimp; omega), hx_ge p.val le_rfl (by omega)]; exact h0
      · rw [show (⟨q.val - 1, by omega⟩ : Fin (m + 1)) = ⟨(q.val - 2) + 1, by omega⟩ from
            Fin.ext (by dsimp; omega), hx_ge (q.val - 2) (by omega) (by omega),
          hx_ge (q.val - 1) (by omega) (by omega)]
        convert hstep (q.val - 2) (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)
    have hyl := (hR (q.val - 1) (by omega)).mp hxl
    rwa [hy_lt (q.val - 1) (by omega),
      show (⟨q.val - 1 + 1, by omega⟩ : Fin (m + 1)) = q from Fin.ext (by dsimp; omega),
      ← hval] at hyl
  by_cases hdir : a ≤ w ⟨p.val, by omega⟩
  · obtain ⟨hinc, hlast⟩ := hchain (· ≤ ·) hsig' hdir
    have hmono : ∀ {i j : ℕ}, p.val ≤ i → (hij : i ≤ j) → (hj : j < q.val) →
        w ⟨i, by omega⟩ ≤ w ⟨j, by omega⟩ := by
      intro i j hpi hij; induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih => intro hj; exact (ih (by omega)).trans (hinc j (by omega) hj)
    have hconst : ∀ j : ℕ, p.val ≤ j → (hj : j < q.val) → w ⟨j, by omega⟩ = a := fun j hpj hj ↦
      le_antisymm ((hmono hpj (by omega) (by omega)).trans hlast) (hdir.trans (hmono le_rfl hpj hj))
    funext i
    rcases lt_trichotomy i.val p.val with hip | hip | hip
    · rw [congrArg x (Fin.ext (val_succAbove_lt (a := p) (r := ⟨i.val, by omega⟩) hip)).symm]
      exact (hy_lt i.val (by omega)).symm
    · rw [Fin.ext hip, show x p = a from rfl, ← hconst p.val le_rfl hp_lt_q, ← hy_lt p.val hp_lt_q]
    · have hx1 : x i = w ⟨i.val - 1, by omega⟩ := by
        convert hx_ge (i.val - 1) (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)
      rcases lt_trichotomy i.val q.val with hiq | hiq | hiq
      · rw [hx1, hconst (i.val - 1) (by omega) (by omega), ← hconst i.val (by omega) hiq,
          ← hy_lt i.val hiq]
      · rw [hx1, hconst (i.val - 1) (by omega) (by omega), Fin.ext hiq]; exact hval
      · have hs : q.succAbove ⟨i.val - 1, by omega⟩ = i :=
          Fin.ext (by rw [val_succAbove_ge (by dsimp; omega)]; dsimp; omega)
        rw [hx1, (congrArg y hs.symm).trans (congrFun hdel.symm ⟨i.val - 1, by omega⟩)]
  · obtain ⟨hdec, hlast⟩ := hchain (fun u v ↦ ¬ u ≤ v) (fun j hj ↦ not_congr (hsig' j hj)) hdir
    have hanti : ∀ {j : ℕ}, p.val ≤ j → (hj : j < q.val) →
        w ⟨j, by omega⟩ ≤ w ⟨p.val, by omega⟩ := by
      intro j hpj; induction j, hpj using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hpj ih =>
        intro hj; exact (le_of_lt (lt_of_not_ge (hdec j hpj hj))).trans (ih (by omega))
    exact absurd ((hanti (by omega) (by omega)).trans (le_of_lt (lt_of_not_ge hdir)))
      (not_le_of_gt (lt_of_not_ge hlast))

/-- **Tenengolts Single-SID Uniqueness on $\mathcal{M}(\boldsymbol m)$** (§5.3):
if two multipermutations in $\mathcal{M}(\boldsymbol m)$ share the same VT syndrome
$\mathrm{VT}_n(x) = \mathrm{VT}_n(y)$ and a common 1-SID descendant, then $x = y$. -/
theorem mpVTSyndrome_single_sid_unique {k : ℕ} {m : Fin k → ℕ} {x y : MultiPerm m}
    {w : List (Fin k)} (hsyn : mpVTSyndrome x.1 = mpVTSyndrome y.1)
    (hx : w ∈ mpSIDDescendantsExact 1 x.1) (hy : w ∈ mpSIDDescendantsExact 1 y.1) : x = y := by
  have hmain : ∀ (n : ℕ) (u v : Fin n → Fin k),
      (∀ a, symCount u a = symCount v a) → mpVTSyndrome u = mpVTSyndrome v →
      w ∈ mpSIDDescendantsExact 1 u → w ∈ mpSIDDescendantsExact 1 v → u = v := by
    intro n u v hcnt hvt hu hv
    cases n with
    | zero => exact funext fun i ↦ i.elim0
    | succ r =>
      cases r with
      | zero =>
        have hpos : 0 < symCount v (u 0) := by
          rw [← hcnt, symCount_def]
          exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        rw [symCount_def] at hpos
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        have hvj : v j = u 0 := (Finset.mem_filter.mp hj).2
        funext i
        have hi0 : i = 0 := Fin.ext (by omega)
        have hj0 : j = 0 := Fin.ext (by omega)
        rw [hi0, ← hvj, hj0]
      | succ s =>
        obtain ⟨p, hp⟩ := (mem_mpSIDDescendantsExact_one_iff u w).mp hu
        obtain ⟨q, hq⟩ := (mem_mpSIDDescendantsExact_one_iff v w).mp hv
        have hdel : delOneVec u p = delOneVec v q := List.ofFn_injective (hp.trans hq.symm)
        have hval : u p = v q := by
          have h1 := count_mpDelSID_add {p} u (u p); have h2 := count_mpDelSID_add {q} v (u p)
          rw [mpDelSID_singleton, hp] at h1; rw [mpDelSID_singleton, hq] at h2
          rw [show ({p} : Finset (Fin (s + 2))).filter (fun i ↦ u i = u p) = {p} by simp,
            Finset.card_singleton] at h1
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have := hcnt (u p); omega :
            0 < (({q} : Finset (Fin (s + 2))).filter (fun i ↦ v i = u p)).card)
          rw [Finset.mem_filter, Finset.mem_singleton] at hj; exact (hj.1 ▸ hj.2).symm
        obtain ⟨d₁, hd₁⟩ := exists_deleteAt_mpSignature_delOneVec u p
        obtain ⟨d₂, hd₂⟩ := exists_deleteAt_mpSignature_delOneVec v q
        have hsig : mpSignature u = mpSignature v :=
          TauCeti.vtCode_single_deletion_unique (n := s + 1)
            (a := mpVTSyndrome u) rfl hvt.symm (hd₁.symm.trans (by rw [hdel, hd₂]))
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · exact eq_of_delOneVec_eq_of_mpSignature_eq_of_lt hpq hdel hval hsig
        · funext i
          by_cases hip : i = p
          · exact hip ▸ hval
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hip; exact congrFun hdel j
        · exact (eq_of_delOneVec_eq_of_mpSignature_eq_of_lt hqp hdel.symm hval.symm
            hsig.symm).symm
  exact Subtype.ext (hmain (profileLen m) x.1 y.1 (fun a ↦ (x.2 a).trans (y.2 a).symm) hsyn hx hy)

private lemma exists_finset_one_sid_cover {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : t ≤ profileLen m) (y : List (Fin k)) :
    ∃ R : Finset (List (Fin k)), R.card ≤ t.factorial * (profileLen m - 1).choose (t - 1) ∧
      ∀ x : MultiPerm m, y ∈ mpSIDDescendantsExact t x.1 →
        ∃ ρ ∈ R, ρ ∈ mpSIDDescendantsExact 1 x.1 := by
  set P := Finset.univ.filter fun x : MultiPerm m ↦ y ∈ mpSIDDescendantsExact t x.1
  by_cases hP : P.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hP
    obtain ⟨I₀, hI₀, hdel₀⟩ := mem_mpSIDDescendantsExact_iff.mp (Finset.mem_filter.mp hx₀).2
    have hy : y.length = (profileLen m - 1) - (t - 1) := by
      rw [← hdel₀, length_mpDelSID, hI₀]; omega
    let δ : Fin k → ℕ := fun a ↦ m a - y.count a
    obtain ⟨hδ, -, -⟩ := exists_perm_of_mpDelSID x₀ I₀ hI₀ hdel₀
    let Dom := { S : Finset (Fin (profileLen m - 1)) // S.card = t - 1 } × Equiv.Perm (Fin t)
    let g : Dom → List (Fin k) := fun pair ↦ List.ofFn (insertWord y hy
      (fun j : Fin (t - 1) ↦ blockOf δ (finCongr hδ.symm (pair.2 ⟨j.val + 1, by omega⟩))) pair.1)
    refine ⟨Finset.univ.image g, Finset.card_image_le.trans_eq (by
      rw [Finset.card_univ, Fintype.card_prod, mpCard_subtype_card_eq, Fintype.card_perm,
        Fintype.card_fin, mul_comm]), fun x hx ↦ ?_⟩
    obtain ⟨I, hI, hdel⟩ := mem_mpSIDDescendantsExact_iff.mp hx
    obtain ⟨_, σ, hσ⟩ := exists_perm_of_mpDelSID x I hI hdel
    let p : Fin (profileLen m) := I.orderEmbOfFin hI ⟨0, ht⟩
    have hpI : p ∈ I := Finset.orderEmbOfFin_mem I hI ⟨0, ht⟩
    have h1 : ({p} : Finset (Fin (profileLen m))).card = 1 := Finset.card_singleton p
    have hpc : ({p}ᶜ : Finset (Fin (profileLen m))).card = profileLen m - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, h1]
    let emb : Fin (profileLen m - 1) ↪o Fin (profileLen m) :=
      ({p}ᶜ : Finset (Fin (profileLen m))).orderEmbOfFin hpc
    let K : Finset (Fin (profileLen m - 1)) := Finset.univ.filter fun u ↦ emb u ∈ I
    have hKimg : K.image emb = I.erase p := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, K]
      refine ⟨fun ⟨u, hu, he⟩ ↦ ⟨he ▸ Finset.notMem_singleton.mp (Finset.mem_compl.mp
          (Finset.orderEmbOfFin_mem _ hpc u)), he ▸ hu⟩, fun ⟨hne, hzI⟩ ↦ ?_⟩
      have hzpc : z ∈ ({p}ᶜ : Finset (Fin (profileLen m))) := by simp [hne]
      let u := (({p}ᶜ : Finset (Fin (profileLen m))).orderIsoOfFin hpc).symm ⟨z, hzpc⟩
      have hv : emb u = z := mpOrderEmbOfFin_symm_apply ({p}ᶜ : Finset (Fin (profileLen m))) hpc _
      exact ⟨u, hv.symm ▸ hzI, hv⟩
    have hK : K.card = t - 1 := by
      rw [← Finset.card_image_of_injective K emb.injective, hKimg,
        Finset.card_erase_of_mem hpI, hI]
    have hKc : Kᶜ.card = (profileLen m - 1) - (t - 1) := by
      rw [Finset.card_compl, Fintype.card_fin, hK]
    have hIc : Iᶜ.card = (profileLen m - 1) - (t - 1) := by
      rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    have hordKc : (Kᶜ.orderEmbOfFin hKc).trans emb = Iᶜ.orderEmbOfFin hIc :=
      Finset.orderEmbOfFin_unique' hIc fun u ↦ by
        have hu := Finset.orderEmbOfFin_mem Kᶜ hKc u
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, K] at hu ⊢
        exact hu
    have hordK : (K.orderEmbOfFin hK).trans emb =
        (OrderEmbedding.ofStrictMono (fun j : Fin (t - 1) ↦ (⟨j.val + 1, by omega⟩ : Fin t))
          fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_right h 1)).trans (I.orderEmbOfFin hI) := by
      have hIep : (I.erase p).card = t - 1 := by rw [Finset.card_erase_of_mem hpI, hI]
      exact (Finset.orderEmbOfFin_unique' hIep fun j ↦ by
          rw [← hKimg]; exact Finset.mem_image_of_mem emb (Finset.orderEmbOfFin_mem K hK j)).trans
        (Finset.orderEmbOfFin_unique' hIep fun j ↦ Finset.mem_erase.mpr
          ⟨ne_of_gt ((I.orderEmbOfFin hI).lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.zero_lt_succ j.val))),
           Finset.orderEmbOfFin_mem I hI _⟩).symm
    refine ⟨mpDelSID {p} x.1, Finset.mem_image.mpr ⟨(⟨K, hK⟩, σ), Finset.mem_univ _, ?_⟩,
      mem_mpSIDDescendantsExact_iff.mpr ⟨{p}, h1, rfl⟩⟩
    refine List.ext_getElem (by simp [g, h1]) fun i hi₁ _ ↦ ?_
    have hi' : i < profileLen m - 1 := by simpa [g] using hi₁
    have hi2 : i < profileLen m - ({p} : Finset (Fin (profileLen m))).card := by rw [h1]; exact hi'
    simp only [g, mpDelSID_def, delSIDList_def, List.getElem_ofFn, delSID_apply, insertWord_apply]
    rw [mpOrderEmbOfFin_cast ({p}ᶜ : Finset (Fin (profileLen m)))
      (by rw [Finset.card_compl, Fintype.card_fin]) hpc ⟨i, hi2⟩ ⟨i, hi'⟩ rfl]
    split_ifs with hmem
    · let j := (K.orderIsoOfFin hK).symm ⟨⟨i, hi'⟩, hmem⟩
      have hKj : K.orderEmbOfFin hK j = ⟨i, hi'⟩ := mpOrderEmbOfFin_symm_apply K hK ⟨⟨i, hi'⟩, hmem⟩
      have hstep : emb ⟨i, hi'⟩ = I.orderEmbOfFin hI ⟨j.val + 1, by omega⟩ := by
        rw [← hKj]
        exact congrArg (fun f : Fin (t - 1) ↪o Fin (profileLen m) ↦ f j) hordK
      rw [hstep, hσ]
    · let j := (Kᶜ.orderIsoOfFin hKc).symm ⟨⟨i, hi'⟩, Finset.mem_compl.mpr hmem⟩
      have hKcj : Kᶜ.orderEmbOfFin hKc j = ⟨i, hi'⟩ :=
        mpOrderEmbOfFin_symm_apply Kᶜ hKc ⟨⟨i, hi'⟩, Finset.mem_compl.mpr hmem⟩
      have hstep : emb ⟨i, hi'⟩ = Iᶜ.orderEmbOfFin hIc j := by
        rw [← hKcj]
        exact congrArg (fun f : Fin _ ↪o Fin (profileLen m) ↦ f j) hordKc
      have hIc' : Iᶜ.card = profileLen m - t := by rw [Finset.card_compl, Fintype.card_fin, hI]
      have hy' : y.length = profileLen m - t := by rw [hy]; omega
      have hheq : (profileLen m - 1) - (t - 1) = profileLen m - t := by omega
      rw [hstep, ← mpOrderEmbOfFin_cast Iᶜ hIc' hIc (finCongr hheq j) j rfl,
        ← get_of_mpDelSID_eq hI hdel hIc' hy' (finCongr hheq j)]; rfl
  · exact ⟨∅, by simp, fun x hx ↦
      absurd (show x ∈ P from Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
        (by rw [Finset.not_nonempty_iff_eq_empty.mp hP]; simp)⟩

/-- **Residual SID Parent List** (`mp:lem:sid-residual-list`): for $1 \le t \le n$, every
sequence $y$ and syndrome $a \in \mathbb{Z}_n$ admit at most $t! \binom{n-1}{t-1}$ exact-$t$ SID
parents in $\mathcal{M}(\boldsymbol m)$ with $\mathrm{VT}_n(x) = a$. -/
theorem card_mpSID_residual_parents_le {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : t ≤ profileLen m) (y : List (Fin k)) (a : ZMod (profileLen m)) :
    (Finset.univ.filter fun x : MultiPerm m ↦
      y ∈ mpSIDDescendantsExact t x.1 ∧ mpVTSyndrome x.1 = a).card ≤
      t.factorial * (profileLen m - 1).choose (t - 1) := by
  obtain ⟨R, hRcard, hRcov⟩ := exists_finset_one_sid_cover m ht hn y
  refine (mpCard_le_mul_of_cover (T := R) (c := 1)
    (f := fun ρ ↦ Finset.univ.filter fun x : MultiPerm m ↦
      ρ ∈ mpSIDDescendantsExact 1 x.1 ∧ mpVTSyndrome x.1 = a)
    (fun x hx ↦ by
      obtain ⟨ρ, hρR, hρx⟩ := hRcov x (Finset.mem_filter.mp hx).2.1
      exact Finset.mem_biUnion.mpr
        ⟨ρ, hρR, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hρx, (Finset.mem_filter.mp hx).2.2⟩⟩)
    (fun _ _ ↦ Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
      mpVTSyndrome_single_sid_unique
        ((Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm)
        (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1)).trans
    (by simpa using hRcard)

/-- Residual SID parent-list parameter $L^{\mathrm{SID}}_{n,t} = t! \binom{n-1}{t-1}$. -/
def mpInnerSIDL (n t : ℕ) : ℕ :=
  t.factorial * (n - 1).choose (t - 1)

/-- Inner multipermutation SID syndrome $\mathsf{K}^{\mathrm{SID}}_{\boldsymbol m, t}$
(`mp:thm:sid-inner`). -/
noncomputable def mpInnerSIDSyndrome {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    ZMod (profileLen m) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) :=
  residualAmpSyndrome .sid m t (mpInnerSIDL (profileLen m) t) (fun z ↦ mpVTSyndrome z.1) x

/-- Cardinality of the ambient range $\mathcal{S}^{\mathrm{SID}}_{\boldsymbol m, t}$ of
`mpInnerSIDSyndrome` (`mp:thm:sid-inner`). -/
def mpInnerSIDSpaceCard {k : ℕ} (m : Fin k → ℕ) (t : ℕ) : ℕ :=
  profileLen m *
    (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ^ 2

/-- Exact cardinality of the codomain of `mpInnerSIDSyndrome` equals `mpInnerSIDSpaceCard m t`
for $n \ge 1$. -/
theorem card_mpInnerSIDCodomain {k : ℕ} (m : Fin k → ℕ) (t : ℕ) [NeZero (profileLen m)] :
    Fintype.card (ZMod (profileLen m) ×
        ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
        ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t)))) =
      mpInnerSIDSpaceCard m t := by
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, mpInnerSIDSpaceCard, sq]

/-- **Inner Multipermutation SID Syndrome (Correction)** (`mp:thm:sid-inner`):
for $1 \le t < n$, every syndrome class of $\mathsf{K}^{\mathrm{SID}}_{\boldsymbol m, t}$
corrects up to $t$ SIDs. -/
theorem mpInnerSIDSyndrome_fiber_corrects {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : t < profileLen m)
    (γ : ZMod (profileLen m) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t)))) :
    IsMPSIDCode m t
      (Finset.univ.filter fun x : MultiPerm m ↦ mpInnerSIDSyndrome m t x = γ) :=
  residualAmpSyndrome_corrects .sid m (by omega) (le_of_lt hn) (fun z ↦ mpVTSyndrome z.1)
    (fun a y ↦ card_mpSID_residual_parents_le m ht (le_of_lt hn) y a) γ

private lemma residualAmpK_le_of_mul_choose {n t c : ℕ} (ht : 1 ≤ t) (hn : t < n) (hc : 1 ≤ c) :
    residualAmpK n t (c * (t.factorial * (n - 1).choose (t - 1))) ≤
      c * t.factorial * n ^ (2 * t - 1) := by
  refine max_le ((le_self_pow₀ (by omega) (by omega)).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc (Nat.factorial_pos t)))) ?_
  have hc1 : n.choose t ≤ n ^ t := mpChoose_le_pow_self n t
  have hc2 : (n - 1).choose (t - 1) ≤ n ^ (t - 1) :=
    (mpChoose_le_pow_self (n - 1) (t - 1)).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
  calc n.choose t * (c * (t.factorial * (n - 1).choose (t - 1)))
      ≤ n ^ t * (c * (t.factorial * n ^ (t - 1))) := by gcongr
    _ = c * t.factorial * (n ^ t * n ^ (t - 1)) := by ring
    _ = c * t.factorial * n ^ (2 * t - 1) := by
          rw [← pow_add, show t + (t - 1) = 2 * t - 1 by omega]

/-- **Inner Multipermutation SID Syndrome (Range Bound)** (`mp:thm:sid-inner`):
for $1 \le t < n$, $|\mathcal{S}^{\mathrm{SID}}_{\boldsymbol m, t}| < 64 (t!)^2 n^{4t - 1}$. -/
theorem mpInnerSIDSpaceCard_lt {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : t < profileLen m) :
    mpInnerSIDSpaceCard m t < 64 * (t.factorial) ^ 2 * (profileLen m) ^ (4 * t - 1) := by
  set n := profileLen m; set K := residualAmpK n t (mpInnerSIDL n t)
  have hKle : K ≤ t.factorial * n ^ (2 * t - 1) := by
    simpa [K, mpInnerSIDL] using
      residualAmpK_le_of_mul_choose (n := n) (t := t) (c := 1) ht hn le_rfl
  calc mpInnerSIDSpaceCard m t = n * (twoStageQ1 K) ^ 2 := rfl
    _ < n * (64 * K ^ 2) := Nat.mul_lt_mul_of_pos_left
          (twoStageQ1_sq_lt (le_trans (by omega) (le_max_left n _))) (by omega)
    _ ≤ n * (64 * (t.factorial * n ^ (2 * t - 1)) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKle 2))
    _ = 64 * (t.factorial) ^ 2 * (n ^ 1 * n ^ (2 * (2 * t - 1))) := by
          rw [mul_pow, ← pow_mul, mul_comm (2 * t - 1) 2]; ring
    _ = 64 * (t.factorial) ^ 2 * n ^ (4 * t - 1) := by
          rw [← pow_add, show 1 + 2 * (2 * t - 1) = 4 * t - 1 by omega]

/-! ### 7. Profile-Sensitive Inner Syndromes for Multipermutation PIDs (§5.4) -/

/-- Secondary modulus $n^{\varepsilon(\boldsymbol m)}$ for the profile-sensitive base PID syndrome
($1$ when $\varepsilon(\boldsymbol m) = 0$, $n$ when $\varepsilon(\boldsymbol m) = 1$). -/
def mpBasePIDMod2 {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  (profileLen m) ^ (hasSingletonClass m)

/-- Ambient range of the base PID syndrome $b^{\mathrm{PID}}_{\boldsymbol m}$, with exact
cardinality $n^{1 + \varepsilon(\boldsymbol m)}$ for $n \ge 1$. -/
abbrev MPBasePIDRange {k : ℕ} (m : Fin k → ℕ) : Type :=
  ZMod (profileLen m) × ZMod (mpBasePIDMod2 m)

instance instNeZeroMPBasePIDMod2 {k : ℕ} (m : Fin k → ℕ) [NeZero (profileLen m)] :
    NeZero (mpBasePIDMod2 m) := by
  unfold mpBasePIDMod2; infer_instance

/-- Exact cardinality of `MPBasePIDRange m` is $n^{1 + \varepsilon(\boldsymbol m)}$ for $n \ge 1$.
-/
theorem card_mpBasePIDRange {k : ℕ} (m : Fin k → ℕ) [NeZero (profileLen m)] :
    Fintype.card (MPBasePIDRange m) = (profileLen m) ^ (1 + hasSingletonClass m) := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card, mpBasePIDMod2, pow_add, pow_one]

/-- Profile-sensitive base PID syndrome $b^{\mathrm{PID}}_{\boldsymbol m}(x)$
(`mp:eq:pid-base-syndrome`): equals $\mathrm{VT}_n(x)$ when $\varepsilon(\boldsymbol m) = 0$ and
$\nu_n(\mathrm{Lift}(x))$ when $\varepsilon(\boldsymbol m) = 1$. -/
def mpBasePIDSyndrome {k : ℕ} (m : Fin k → ℕ) (x : MultiPerm m) : MPBasePIDRange m :=
  if h : hasSingletonClass m = 0 then
    (mpVTSyndrome x.1, 0)
  else
    have h1 : hasSingletonClass m = 1 := hasSingletonClass_eq_one_of_ne_zero h
    let v := singlePIDSyndrome (profileLen m) (stableLift x.1)
    (v.1, cast (congrArg ZMod (by rw [mpBasePIDMod2, h1, pow_one])) v.2)

/-- **One-PID Base Partition** (`mp:lem:one-pid-base`): for a positive profile
$\boldsymbol m \in \mathbb{Z}_{>0}^k$, two multipermutations with the same base PID syndrome
$b^{\mathrm{PID}}_{\boldsymbol m}(x) = b^{\mathrm{PID}}_{\boldsymbol m}(y)$ and a common
1-PID descendant are equal. -/
theorem mpBasePIDSyndrome_single_pid_unique {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ a : Fin k, 1 ≤ m a) {x y : MultiPerm m} {w : List ℕ}
    (hsyn : mpBasePIDSyndrome m x = mpBasePIDSyndrome m y)
    (hx : w ∈ mpPIDDescendantsExact 1 x.1) (hy : w ∈ mpPIDDescendantsExact 1 y.1) : x = y := by
  by_cases hε : hasSingletonClass m = 0
  · have hge2 : ∀ a : Fin k, 2 ≤ m a := fun a ↦ by
      have hne1 : m a ≠ 1 := (hasSingletonClass_eq_zero_iff m).mp hε a
      have := hm a; omega
    have hpid_eq_map : ∀ (z : MultiPerm m) (I : Finset (Fin (profileLen m))),
        I.card = 1 → mpDelPID I z.1 = (mpDelSID I z.1).map Fin.val := fun z I hI ↦ by
      have himg : Finset.univ.image (delSID I z.1) = Finset.univ := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        have hcnt := count_mpDelSID_add I z.1 a
        have hle : (I.filter fun i ↦ z.1 i = a).card ≤ 1 := hI ▸ Finset.card_filter_le I _
        have hpos : 0 < (mpDelSID I z.1).count a := by
          have := hge2 a; rw [z.2 a] at hcnt; omega
        exact List.mem_ofFn.mp
          (by simpa [mpDelSID_def, delSIDList_def] using List.count_pos_iff.mp hpos)
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      have hi' : i < profileLen m - I.card := by simpa using hi₁
      simp only [mpDelPID_def, mpDelSID_def, delSIDList_def, List.getElem_ofFn, List.getElem_map,
        mstd_apply, himg]
      have hflt : (Finset.univ.filter fun b : Fin k ↦ b < delSID I z.1 ⟨i, hi'⟩) =
          Finset.Iio (delSID I z.1 ⟨i, hi'⟩) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rw [hflt, Fin.card_Iio]
    obtain ⟨I₁, hI₁, hw₁⟩ := mem_mpPIDDescendantsExact_iff.mp hx
    obtain ⟨I₂, hI₂, hw₂⟩ := mem_mpPIDDescendantsExact_iff.mp hy
    have hsid_eq : mpDelSID I₁ x.1 = mpDelSID I₂ y.1 :=
      List.map_injective_iff.mpr Fin.val_injective
        ((hpid_eq_map x I₁ hI₁).symm.trans (hw₁.trans (hw₂.symm.trans (hpid_eq_map y I₂ hI₂))))
    simp only [mpBasePIDSyndrome, hε, ↓reduceDIte] at hsyn
    exact mpVTSyndrome_single_sid_unique (congrArg Prod.fst hsyn)
      (mem_mpSIDDescendantsExact_iff.mpr ⟨I₁, hI₁, rfl⟩)
      (mem_mpSIDDescendantsExact_iff.mpr ⟨I₂, hI₂, hsid_eq.symm⟩)
  · simp only [mpBasePIDSyndrome, hε, ↓reduceDIte] at hsyn
    have hcast_inj : ∀ {α β : Type} (he : α = β) {a b : α}, cast he a = cast he b → a = b := by
      rintro _ _ rfl _ _ h; exact h
    have hv1 : (singlePIDSyndrome (profileLen m) (stableLift x.1)).1 =
        (singlePIDSyndrome (profileLen m) (stableLift y.1)).1 :=
      (Prod.mk.inj hsyn).1
    have hv2 : (singlePIDSyndrome (profileLen m) (stableLift x.1)).2 =
        (singlePIDSyndrome (profileLen m) (stableLift y.1)).2 :=
      hcast_inj _ (Prod.mk.inj hsyn).2
    have hv : singlePIDSyndrome (profileLen m) (stableLift x.1) =
        singlePIDSyndrome (profileLen m) (stableLift y.1) := Prod.ext hv1 hv2
    exact stableLift_injective_on_multiPerm m
      (singlePIDSyndrome_eq_of_common_one_pid hv (stableLift_delPID_mem hx)
        (stableLift_delPID_mem hy))

/-- **One-PID Base Partition (Code Form)** (`mp:lem:one-pid-base`): for $1 \le n$ and a positive
profile, every syndrome class of $b^{\mathrm{PID}}_{\boldsymbol m}$ corrects a single
multipermutation PID. -/
theorem mpBasePIDSyndrome_fiber_corrects_one {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ a : Fin k, 1 ≤ m a) (hn : 1 ≤ profileLen m) (β : MPBasePIDRange m) :
    IsMPPIDCode m 1 (Finset.univ.filter fun x : MultiPerm m ↦ mpBasePIDSyndrome m x = β) := by
  rw [isMPPIDCode_iff_isMPCode, isMPCode_iff_isIndepSet .pid hn]
  intro x hx y hy hne hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  obtain ⟨w, hwx, hwy⟩ := Finset.not_disjoint_iff.mp hadj.2
  exact hne (mpBasePIDSyndrome_single_pid_unique hm (hx.trans hy.symm) hwx hwy)

private def mstdList {k : ℕ} (l : List (Fin k)) : List ℕ :=
  List.ofFn (mstd l.get)

private lemma mstdList_mpDelSID {k n : ℕ} (I : Finset (Fin n)) (x : Fin n → Fin k) :
    mstdList (mpDelSID I x) = mpDelPID I x := by
  have hlen : (mpDelSID I x).length = n - I.card := length_mpDelSID I x
  have hcomp : (mpDelSID I x).get = delSID I x ∘ finCongr hlen := funext fun i ↦ by
    rw [List.get_eq_getElem]; simp only [mpDelSID_def, delSIDList_def, List.getElem_ofFn]; rfl
  refine List.ext_getElem (by simp [mstdList, hlen]) fun i _ _ ↦ ?_
  simp only [mstdList, mpDelPID_def, List.getElem_ofFn, hcomp, mstd_comp_equiv]; rfl

/-- **Residual PID Parent List** (`mp:lem:pid-residual-list`): for a positive profile and
$1 \le t \le n$, every standardized sequence $y$ and base syndrome $\beta$ admit at most
$B_t(\boldsymbol m)\, t! \binom{n-1}{t-1}$ exact-$t$ PID parents in $\mathcal{M}(\boldsymbol m)$
with $b^{\mathrm{PID}}_{\boldsymbol m}(x) = \beta$. -/
theorem card_mpPID_residual_parents_le {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ} (ht : 1 ≤ t) (hn : t ≤ profileLen m)
    (y : List ℕ) (β : MPBasePIDRange m) :
    (Finset.univ.filter fun x : MultiPerm m ↦
      y ∈ mpPIDDescendantsExact t x.1 ∧ mpBasePIDSyndrome m x = β).card ≤
      profileAmbiguity m t * (t.factorial * (profileLen m - 1).choose (t - 1)) := by
  rw [profileAmbiguity_def]
  refine mpCard_le_mul_of_cover (T := vanishSets m t)
    (f := fun A ↦ Finset.univ.filter fun x : MultiPerm m ↦
      uncompressWord A y ∈ mpSIDDescendantsExact t x.1 ∧ mpBasePIDSyndrome m x = β)
    (fun x hx ↦ by
      obtain ⟨A, hA, hmem⟩ := exists_vanishSet_uncompressWord (Finset.mem_filter.mp hx).2.1
      exact Finset.mem_biUnion.mpr
        ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem, (Finset.mem_filter.mp hx).2.2⟩⟩)
    (fun A _ ↦ by
      obtain ⟨R, hRcard, hRcov⟩ := exists_finset_one_sid_cover m ht hn (uncompressWord A y)
      refine (mpCard_le_mul_of_cover (T := R.image mstdList) (c := 1)
        (f := fun ρ ↦ Finset.univ.filter fun x : MultiPerm m ↦
          ρ ∈ mpPIDDescendantsExact 1 x.1 ∧ mpBasePIDSyndrome m x = β)
        (fun x hx ↦ by
          obtain ⟨ρ₀, hρ₀R, hρ₀x⟩ := hRcov x (Finset.mem_filter.mp hx).2.1
          obtain ⟨I, hI, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hρ₀x
          exact Finset.mem_biUnion.mpr ⟨mstdList (mpDelSID I x.1),
            Finset.mem_image_of_mem mstdList hρ₀R,
            Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              mem_mpPIDDescendantsExact_iff.mpr ⟨I, hI, (mstdList_mpDelSID I x.1).symm⟩,
              (Finset.mem_filter.mp hx).2.2⟩⟩)
        (fun _ _ ↦ Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
          mpBasePIDSyndrome_single_pid_unique hm
            ((Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm)
            (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1)).trans ?_
      rw [mul_one]; exact Finset.card_image_le.trans hRcard)

/-- Residual PID parent-list parameter
$L^{\mathrm{PID,dir}}_{\boldsymbol m, t} = B_t(\boldsymbol m)\, t! \binom{n-1}{t-1}$. -/
def mpInnerPIDDirectL {k : ℕ} (m : Fin k → ℕ) (t : ℕ) : ℕ :=
  profileAmbiguity m t * mpInnerSIDL (profileLen m) t

/-- Profile-sensitive direct inner multipermutation PID syndrome
$\mathsf{K}^{\mathrm{PID,dir}}_{\boldsymbol m, t}$ (`mp:thm:pid-inner-direct`). -/
noncomputable def mpInnerPIDDirectSyndrome {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    MPBasePIDRange m ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) :=
  residualAmpSyndrome .pid m t (mpInnerPIDDirectL m t) (mpBasePIDSyndrome m) x

/-- Cardinality of the ambient range $\mathcal{S}^{\mathrm{PID,dir}}_{\boldsymbol m, t}$ of
`mpInnerPIDDirectSyndrome` (`mp:thm:pid-inner-direct`). -/
def mpInnerPIDDirectSpaceCard {k : ℕ} (m : Fin k → ℕ) (t : ℕ) : ℕ :=
  (profileLen m) ^ (1 + hasSingletonClass m) *
    (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ^ 2

/-- Exact cardinality of the codomain of `mpInnerPIDDirectSyndrome` equals
`mpInnerPIDDirectSpaceCard m t` for $n \ge 1$. -/
theorem card_mpInnerPIDDirectCodomain {k : ℕ} (m : Fin k → ℕ) (t : ℕ) [NeZero (profileLen m)] :
    Fintype.card (MPBasePIDRange m ×
        ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
        ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t)))) =
      mpInnerPIDDirectSpaceCard m t := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
    mpBasePIDMod2, mpInnerPIDDirectSpaceCard, pow_add, pow_one, sq]

/-- **Profile-Sensitive Inner PID Syndrome (Correction)** (`mp:thm:pid-inner-direct`):
for a positive profile and $1 \le t < n$, every syndrome class of
$\mathsf{K}^{\mathrm{PID,dir}}_{\boldsymbol m, t}$ corrects up to $t$ multipermutation PIDs. -/
theorem mpInnerPIDDirectSyndrome_fiber_corrects {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ} (ht : 1 ≤ t) (hn : t < profileLen m)
    (γ : MPBasePIDRange m ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t)))) :
    IsMPPIDCode m t
      (Finset.univ.filter fun x : MultiPerm m ↦ mpInnerPIDDirectSyndrome m t x = γ) :=
  residualAmpSyndrome_corrects .pid m (by omega) (le_of_lt hn) (mpBasePIDSyndrome m)
    (fun β y ↦ card_mpPID_residual_parents_le m hm ht (le_of_lt hn) y β) γ

/-- **Profile-Sensitive Inner PID Syndrome (Range Bounds)** (`mp:thm:pid-inner-direct`,
`mp:eq:direct-pid-range-exponent`): for a positive profile and $1 \le t < n$,
$|\mathcal{S}^{\mathrm{PID,dir}}_{\boldsymbol m, t}| <
64 (t!)^2 B_t(\boldsymbol m)^2 n^{4t - 1 + \varepsilon(\boldsymbol m)} \le
64 ((t+1) t!)^2 n^{4t - 1 + \varepsilon(\boldsymbol m) + 2 \eta_t(\boldsymbol m)}$. -/
theorem mpInnerPIDDirectSpaceCard_lt {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ} (ht : 1 ≤ t) (hn : t < profileLen m) :
    mpInnerPIDDirectSpaceCard m t <
        64 * (t.factorial) ^ 2 * (profileAmbiguity m t) ^ 2 *
          (profileLen m) ^ (4 * t - 1 + hasSingletonClass m) ∧
      64 * (t.factorial) ^ 2 * (profileAmbiguity m t) ^ 2 *
          (profileLen m) ^ (4 * t - 1 + hasSingletonClass m) ≤
        64 * ((t + 1) * t.factorial) ^ 2 *
          (profileLen m) ^ (4 * t - 1 + hasSingletonClass m + 2 * maxVanishCard m t) := by
  set n := profileLen m; set B := profileAmbiguity m t
  set ε := hasSingletonClass m; set K := residualAmpK n t (mpInnerPIDDirectL m t)
  have hKle : K ≤ B * t.factorial * n ^ (2 * t - 1) :=
    residualAmpK_le_of_mul_choose ht hn (one_le_profileAmbiguity m t)
  have hB : B ≤ (t + 1) * n ^ (maxVanishCard m t) :=
    (profileAmbiguity_le hm t).1.trans (profileAmbiguity_le hm t).2
  refine ⟨?_, ?_⟩
  · calc mpInnerPIDDirectSpaceCard m t = n ^ (1 + ε) * (twoStageQ1 K) ^ 2 := rfl
      _ < n ^ (1 + ε) * (64 * K ^ 2) := Nat.mul_lt_mul_of_pos_left
            (twoStageQ1_sq_lt (le_trans (by omega) (le_max_left n _))) (Nat.pow_pos (by omega))
      _ ≤ n ^ (1 + ε) * (64 * (B * t.factorial * n ^ (2 * t - 1)) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKle 2))
      _ = 64 * (t.factorial) ^ 2 * B ^ 2 * (n ^ (1 + ε) * n ^ (2 * (2 * t - 1))) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 * t - 1) 2]; ring
      _ = 64 * (t.factorial) ^ 2 * B ^ 2 * n ^ (4 * t - 1 + ε) := by
            rw [← pow_add, show 1 + ε + 2 * (2 * t - 1) = 4 * t - 1 + ε by omega]
  · calc 64 * (t.factorial) ^ 2 * B ^ 2 * n ^ (4 * t - 1 + ε)
        ≤ 64 * (t.factorial) ^ 2 * ((t + 1) * n ^ (maxVanishCard m t)) ^ 2 *
            n ^ (4 * t - 1 + ε) := by gcongr
      _ = 64 * ((t + 1) * t.factorial) ^ 2 *
            (n ^ (4 * t - 1 + ε) * n ^ (2 * maxVanishCard m t)) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (maxVanishCard m t) 2]; ring
      _ = 64 * ((t + 1) * t.factorial) ^ 2 * n ^ (4 * t - 1 + ε + 2 * maxVanishCard m t) := by
            rw [← pow_add]

/-- Profile-independent lifted inner PID syndrome
$\mathsf{K}^{\mathrm{PID,lift}}_{\boldsymbol m, t}(x) = \kappa_{n,t}(\mathrm{Lift}(x))$ (§5.4). -/
def mpInnerPIDLiftSyndrome {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    ZMod (profileLen m) × ZMod (profileLen m) ×
      ZMod (pidQ1 (profileLen m) t) × ZMod (pidQ1 (profileLen m) t) :=
  innerPIDSyndrome (profileLen m) t (stableLift x.1)

/-- **Lifted Inner PID Syndrome (Correction)** (§5.4): for $1 \le t < n$, every syndrome class of
$\mathsf{K}^{\mathrm{PID,lift}}_{\boldsymbol m, t}$ corrects up to $t$ multipermutation PIDs,
with ambient range size $M_{n,t} \le C_t n^{6t - 2}$ (`innerPIDSpaceCard_lt`). -/
theorem mpInnerPIDLiftSyndrome_fiber_corrects {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : t < profileLen m)
    (γ : ZMod (profileLen m) × ZMod (profileLen m) ×
      ZMod (pidQ1 (profileLen m) t) × ZMod (pidQ1 (profileLen m) t)) :
    IsMPPIDCode m t
      (Finset.univ.filter fun x : MultiPerm m ↦ mpInnerPIDLiftSyndrome m t x = γ) := by
  rw [isMPPIDCode_iff_isMPCode, isMPCode_iff_isIndepSet .pid (le_of_lt hn)]
  intro x hx y hy hne hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  obtain ⟨w, hwx, hwy⟩ := Finset.not_disjoint_iff.mp hadj.2
  have hcode := (isPIDCode_iff_isIndepSet (le_of_lt hn) _).mp
    (innerPIDSyndrome_fiber_isPIDCode ht (by omega : t + 1 ≤ profileLen m) γ)
  have hne' : stableLift x.1 ≠ stableLift y.1 := fun heq ↦
    hne (stableLift_injective_on_multiPerm m heq)
  exact hcode (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) hne'
    ⟨hne', Finset.not_disjoint_iff.mpr
      ⟨(finCongr (length_mem_mpPIDDescendantsExact hwx)).permCongr w.stdPerm,
       stableLift_delPID_mem hwx, stableLift_delPID_mem hwy⟩⟩

end Papers.arxiv_2609_37578
