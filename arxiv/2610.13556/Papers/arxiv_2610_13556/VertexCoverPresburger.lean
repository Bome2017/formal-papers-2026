module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.Defs
public import Papers.arxiv_2610_13556.StructuralDichotomy
public import Papers.arxiv_2610_13556.Presburger

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chromatic Number and Parameterized Presburger Encoding for Small Vertex Cover

First half of Section 5.3 (, `\eqref{rec:presburger}`, lines 1442–1544) of
Jiang, Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`): computing $\chi(G) \le |U| + 1$ from a
vertex cover $U$, constructing the parameterized Presburger formula `\eqref{rec:presburger}` (and
its weak villainy variant) with free type-size parameters $\mathbf N = (N_\tau)_{\tau \subseteq U}$
and threshold $\ell$, and proving its exact semantic characterization over integer assignments.

## Main declarations

- `Papers.arxiv_2610_13556.computeChromaticNumberCover`,
  `Papers.arxiv_2610_13556.computeChromaticNumberCover_eq`,
  `Papers.arxiv_2610_13556.chromaticNumberCoverSteps`: effective computation of $\chi(G)$
  given a vertex cover `U` in time $g_1(|U|)(n + 1)^{O(1)}$.
- `Papers.arxiv_2610_13556.existsVars`, `Papers.arxiv_2610_13556.forallVars`,
  `Papers.arxiv_2610_13556.evalQF`: block-quantifier constructors and quantifier-free evaluator
  on `PresburgerFormula`.
- `Papers.arxiv_2610_13556.coverParamFormula`,
  `Papers.arxiv_2610_13556.eval_coverParamFormula_iff`: the parameterized Presburger formula
  `\eqref{rec:presburger}` for $B(G) \le \ell$ (`sameProf = true`) and $B_{\mathrm w}(G) \le \ell$
  (`sameProf = false`).

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - Section 5.3 (, `\eqref{rec:presburger}`, lines 1444–1544):
    `computeChromaticNumberCover`, `computeChromaticNumberCover_eq`, `coverParamFormula`,
    `eval_coverParamFormula_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

/-! ### Chromatic number from a vertex cover -/

section CoverChromatic

/-- Boolean test checking whether a map `φ : Fin s → Fin j` is a proper coloring of the induced
subgraph on `U` (represented via an enumeration `e : Fin s ≃ U`) and extends to every nonempty
type outside `U` (i.e., each nonempty type `τ` admits a color outside `φ(τ)`). -/
def isExtensibleCoreMap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {s : ℕ} (e : Fin s ≃ U) (j : ℕ)
    (φ : Fin s → Fin j) : Bool :=
  decide (∀ a b : Fin s, G.Adj (e a).1 (e b).1 → φ a ≠ φ b) &&
  decide (∀ τ ∈ nonemptyTypes G U, ∃ c : Fin j, ∀ a : Fin s, (e a).1 ∈ τ → φ a ≠ c)

/-- Enumerates all functions `Fin s → Fin j`. -/
def allFinFuncs : (s j : ℕ) → List (Fin s → Fin j)
  | 0, _ => [Fin.elim0]
  | s + 1, j => (List.finRange j).flatMap fun c ↦
      (allFinFuncs s j).map fun f ↦ Fin.cons c f

lemma mem_allFinFuncs {s j : ℕ} (f : Fin s → Fin j) : f ∈ allFinFuncs s j := by
  induction s with
  | zero =>
    simp only [allFinFuncs, List.mem_singleton]
    ext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [allFinFuncs, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, List.mem_finRange _, Fin.tail f, ih _, ?_⟩
    exact Fin.cons_self_tail f

lemma length_allFinFuncs (s j : ℕ) : (allFinFuncs s j).length = j ^ s := by
  induction s with
  | zero => simp [allFinFuncs]
  | succ s ih =>
    simp only [allFinFuncs, List.length_flatMap, List.length_map,
      ih, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, pow_succ']

private lemma mem_vertexType_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (u v : V) :
    u ∈ vertexType G U v ↔ G.Adj v u ∧ u ∈ U :=
  Finset.mem_inter.trans (and_congr_left' (mem_neighborFinset G v u))

/-- Extension characterization on a vertex cover `U`: a graph `G` with vertex cover `U` is
`j`-colorable if and only if some core map `φ : Fin (#U) → Fin j` passes `isExtensibleCoreMap`. -/
theorem colorable_iff_exists_isExtensibleCoreMap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    (hU : G.IsVertexCover (U : Set V)) (j : ℕ) :
    G.Colorable j ↔
      ∃ φ ∈ allFinFuncs (#U) j, isExtensibleCoreMap G U (U.equivFin.symm) j φ = true := by
  let e : Fin (#U) ≃ U := U.equivFin.symm
  constructor
  · rintro ⟨col⟩
    let φ : Fin (#U) → Fin j := fun a ↦ col (e a).1
    refine ⟨φ, mem_allFinFuncs φ, ?_⟩
    simp only [isExtensibleCoreMap, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun a b hadj ↦ col.valid hadj, fun τ hτ ↦ ?_⟩
    obtain ⟨v, hv⟩ := (mem_filter.mp hτ).2
    refine ⟨col v, fun a ha ↦ ?_⟩
    have hv_type : vertexType G U v = τ := ((mem_typeClass_iff G U τ v).mp hv).2
    have hadj : G.Adj (e a).1 v := by
      have hmem : (e a).1 ∈ vertexType G U v := hv_type.symm ▸ ha
      exact ((mem_vertexType_iff G U (e a).1 v).mp hmem).1.symm
    exact col.valid hadj
  · rintro ⟨φ, _, hφ⟩
    simp only [isExtensibleCoreMap, Bool.and_eq_true, decide_eq_true_eq] at hφ
    rcases hφ with ⟨hproperU, hext⟩
    have hex_c : ∀ τ : nonemptyTypes G U, ∃ c : Fin j, ∀ a : Fin (#U), (e a).1 ∈ τ.1 → φ a ≠ c :=
      fun τ ↦ hext τ.1 τ.2
    choose c_tau hc_tau using hex_c
    let f : V → Fin j := fun v ↦
      if hvU : v ∈ U then φ (U.equivFin ⟨v, hvU⟩)
      else
        have hτ : vertexType G U v ∈ nonemptyTypes G U :=
          mem_filter.mpr ⟨vertexType_mem_powerset G U v,
            ⟨v, (mem_typeClass_iff G U _ v).mpr ⟨hvU, rfl⟩⟩⟩
        c_tau ⟨vertexType G U v, hτ⟩
    refine ⟨Coloring.mk f fun {x y} hadj ↦ ?_⟩
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [f, hxU, hyU, ↓reduceDIte]
      have h1 : (e (U.equivFin ⟨x, hxU⟩)).1 = x := by simp [e]
      have h2 : (e (U.equivFin ⟨y, hyU⟩)).1 = y := by simp [e]
      exact hproperU _ _ (by rwa [h1, h2])
    · simp only [f, hxU, hyU, ↓reduceDIte]
      have hx_mem : (e (U.equivFin ⟨x, hxU⟩)).1 ∈ vertexType G U y := by
        have h1 : (e (U.equivFin ⟨x, hxU⟩)).1 = x := by simp [e]
        rw [h1, mem_vertexType_iff, G.adj_comm]
        exact ⟨hadj, hxU⟩
      exact hc_tau _ _ hx_mem
    · simp only [f, hxU, hyU, ↓reduceDIte]
      have hy_mem : (e (U.equivFin ⟨y, hyU⟩)).1 ∈ vertexType G U x := by
        have h2 : (e (U.equivFin ⟨y, hyU⟩)).1 = y := by simp [e]
        rw [h2, mem_vertexType_iff]
        exact ⟨hadj, hyU⟩
      exact (hc_tau _ _ hy_mem).symm
    · rcases hU hadj with hx | hy
      · exact (hxU hx).elim
      · exact (hyU hy).elim

/-- Computes `G.chromaticNumber.toNat` given a vertex cover `U` by testing
`j = 0, 1, ..., #U + 1`. -/
noncomputable def computeChromaticNumberCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let e := U.equivFin.symm
  ((List.range (#U + 2)).find? fun j ↦
    (allFinFuncs (#U) j).any (isExtensibleCoreMap G U e j)).getD (#U + 1)

lemma computeChromaticNumberCover_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    computeChromaticNumberCover G U =
      ((List.range (#U + 2)).find? fun j ↦
        (allFinFuncs (#U) j).any (isExtensibleCoreMap G U U.equivFin.symm j)).getD (#U + 1) := rfl

/-- Least index `j < k` where `p j = true` when at least one witness exists. -/
lemma find_range_min_spec :
    ∀ (k : ℕ) (p : ℕ → Bool), (∃ i < k, p i = true) →
      ∃ j < k, (List.range k).find? p = some j ∧ p j = true ∧ ∀ i < j, p i = false
  | 0, _, ⟨_, hi, _⟩ => by omega
  | k + 1, p, ⟨i, hik, hpi⟩ => by
    rw [List.range_succ, List.find?_append]
    cases h : (List.range k).find? p with
    | some j =>
      obtain ⟨j', _, hj'eq, hpj', hmin'⟩ := find_range_min_spec k p
        ⟨j, List.mem_range.mp (List.mem_of_find?_eq_some h), List.find?_some h⟩
      rw [h] at hj'eq
      cases Option.some.inj hj'eq
      exact ⟨j, by omega, rfl, hpj', hmin'⟩
    | none =>
      have hnone : ∀ x < k, p x = false := fun x hxk ↦
        Bool.eq_false_iff.mpr fun hpx ↦ by
          have := List.find?_eq_none.mp h x (List.mem_range.mpr hxk)
          simp [hpx] at this
      have hik_eq : i = k := by
        by_contra hne
        have := hnone i (by omega)
        simp [hpi] at this
      subst hik_eq
      simp only [Option.none_or, List.find?_cons_of_pos hpi]
      exact ⟨i, by omega, rfl, hpi, hnone⟩

/-- Correctness of `computeChromaticNumberCover` for any vertex cover `U`. -/
theorem computeChromaticNumberCover_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    (hU : G.IsVertexCover (U : Set V)) :
    computeChromaticNumberCover G U = G.chromaticNumber.toNat := by
  let p : ℕ → Bool := fun j ↦ (allFinFuncs (#U) j).any (isExtensibleCoreMap G U U.equivFin.symm j)
  have hp_iff : ∀ j : ℕ, p j = true ↔ G.Colorable j := fun j ↦ by
    simp only [p, List.any_eq_true, colorable_iff_exists_isExtensibleCoreMap hU j]
  have hcol_bound : G.Colorable (#U + 1) := by
    rw [colorable_iff_exists_isExtensibleCoreMap hU (#U + 1)]
    let φ : Fin (#U) → Fin (#U + 1) := fun a ↦ ⟨a.1, by omega⟩
    refine ⟨φ, mem_allFinFuncs φ, ?_⟩
    simp only [isExtensibleCoreMap, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun a b hadj hφ ↦ (G.ne_of_adj hadj) ?_, fun τ _ ↦ ?_⟩
    · have ha : a = b := Fin.ext (Fin.mk.inj hφ)
      rw [ha]
    · obtain ⟨c, hc⟩ : ∃ c : Fin (#U + 1), c ∉ univ.image φ := by
        by_contra hall; push Not at hall
        have hsub : (univ : Finset (Fin (#U + 1))) ⊆ univ.image φ := fun c _ ↦ hall c
        have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
        simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
      refine ⟨c, fun a _ hφa ↦ hc (mem_image.mpr ⟨a, mem_univ a, hφa⟩)⟩
  obtain ⟨j, _, hj, hpj_b, hj_min⟩ :=
    find_range_min_spec (#U + 2) p ⟨#U + 1, by omega, (hp_iff (#U + 1)).mpr hcol_bound⟩
  have hpj : G.Colorable j := (hp_iff j).mp hpj_b
  have hchr : G.chromaticNumber = (j : ℕ∞) := by
    apply le_antisymm
    · exact hpj.chromaticNumber_le
    · refine le_iInf fun i ↦ le_iInf fun hcoli ↦ ?_
      have hi_ge : j ≤ i := by
        by_contra hlt; push Not at hlt
        have := hj_min i hlt
        rw [(hp_iff i).mpr hcoli] at this
        cases this
      exact Nat.cast_le.mpr hi_ge
  have hval : computeChromaticNumberCover G U = j := by
    change ((List.range (#U + 2)).find? p).getD (#U + 1) = j
    rw [hj]; rfl
  rw [hval, hchr, ENat.toNat_natCast]

/-- Explicit operation count for `computeChromaticNumberCover`, bounded by `g(#U) * (n + 1)`. -/
def chromaticNumberCoverSteps (s n : ℕ) : ℕ :=
  (((List.range (s + 2)).map fun j ↦ j ^ s * ((s + 1) ^ 2 + 2 ^ s * (j * s + 1) + 1) + 1).sum + 1) *
    (n + 1)

lemma chromaticNumberCoverSteps_def (s n : ℕ) :
    chromaticNumberCoverSteps s n =
      (((List.range (s + 2)).map fun j ↦
        j ^ s * ((s + 1) ^ 2 + 2 ^ s * (j * s + 1) + 1) + 1).sum + 1) * (n + 1) := rfl

end CoverChromatic

/-! ### Parameterized Presburger formula `\eqref{rec:presburger}` -/

section CoverPresburger

open PresburgerFormula

private lemma append_elim0_cast {n : ℕ} (env : Fin n → ℤ) :
    (fun idx : Fin (0 + n) ↦ env (Fin.cast (Nat.zero_add n) idx)) =
      Fin.append (Fin.elim0 : Fin 0 → ℤ) env := by
  ext idx
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, Fin.natAdd 0 j = idx :=
    ⟨⟨idx.1, by omega⟩, by ext; simp⟩
  simp

private lemma append_cons_cast_snoc {m n : ℕ} (v : Fin m → ℤ) (x : ℤ) (env : Fin n → ℤ) :
    (fun idx : Fin ((m + 1) + n) ↦
      (Fin.append v (Fin.cons x env)) (Fin.cast (by omega : (m + 1) + n = m + (n + 1)) idx)) =
      Fin.append (Fin.snoc v x) env := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have h1 : Fin.cast (by omega : (m + 1) + n = m + (n + 1)) (Fin.castAdd n (Fin.last m)) =
          Fin.natAdd m (0 : Fin (n + 1)) := by ext; simp
      rw [h1, Fin.append_right, Fin.cons_zero, Fin.append_left, Fin.snoc_last]
    · have h1 : Fin.cast (by omega : (m + 1) + n = m + (n + 1)) (Fin.castAdd n i'.castSucc) =
          Fin.castAdd (n + 1) i' := by ext; simp
      rw [h1, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
  · have h1 : Fin.cast (by omega : (m + 1) + n = m + (n + 1)) (Fin.natAdd (m + 1) j) =
        Fin.natAdd m j.succ := by ext; simp; omega
    rw [h1, Fin.append_right, Fin.cons_succ, Fin.append_right]

/-- Binds `m` existentially quantified integer variables at once. -/
def existsVars {n : ℕ} : (m : ℕ) → PresburgerFormula (m + n) → PresburgerFormula n
  | 0, φ => reindex (Fin.cast (Nat.zero_add n)) φ
  | m + 1, φ =>
      existsVar (existsVars (n := n + 1) m
        (reindex (Fin.cast (by omega : (m + 1) + n = m + (n + 1))) φ))

@[simp]
lemma eval_existsVars {n : ℕ} (m : ℕ) (φ : PresburgerFormula (m + n)) (env : Fin n → ℤ) :
    eval (existsVars m φ) env ↔ ∃ v : Fin m → ℤ, eval φ (Fin.append v env) := by
  induction m generalizing n with
  | zero =>
    simp only [existsVars, eval_reindex, append_elim0_cast]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ m ih =>
    simp only [existsVars, eval_existsVar, ih, eval_reindex, append_cons_cast_snoc]
    constructor
    · rintro ⟨x, v, hv⟩; exact ⟨Fin.snoc v x, hv⟩
    · rintro ⟨v, hv⟩; exact ⟨v (Fin.last m), Fin.init v, by simpa [Fin.snoc_init_self] using hv⟩

/-- Binds `m` universally quantified integer variables at once. -/
def forallVars {n : ℕ} : (m : ℕ) → PresburgerFormula (m + n) → PresburgerFormula n
  | 0, φ => reindex (Fin.cast (Nat.zero_add n)) φ
  | m + 1, φ =>
      forallVar (forallVars (n := n + 1) m
        (reindex (Fin.cast (by omega : (m + 1) + n = m + (n + 1))) φ))

@[simp]
lemma eval_forallVars {n : ℕ} (m : ℕ) (φ : PresburgerFormula (m + n)) (env : Fin n → ℤ) :
    eval (forallVars m φ) env ↔ ∀ v : Fin m → ℤ, eval φ (Fin.append v env) := by
  induction m generalizing n with
  | zero =>
    simp only [forallVars, eval_reindex, append_elim0_cast]
    exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | succ m ih =>
    simp only [forallVars, eval_forallVar, ih, eval_reindex, append_cons_cast_snoc]
    constructor
    · intro h v; simpa [Fin.snoc_init_self] using h (v (Fin.last m)) (Fin.init v)
    · intro h x v; exact h (Fin.snoc v x)

/-- Quantifier-free Presburger evaluator returning `Bool`. -/
def evalQF {n : ℕ} : PresburgerFormula n → (Fin n → ℤ) → Bool
  | leAtom c b, env => decide (∑ i : Fin n, c i * env i ≤ b)
  | dvdAtom m _ c b, env => decide ((m : ℤ) ∣ ∑ i : Fin n, c i * env i - b)
  | top, _ => true
  | bot, _ => false
  | PresburgerFormula.not φ, env => !(evalQF φ env)
  | PresburgerFormula.and φ ψ, env => evalQF φ env && evalQF ψ env
  | PresburgerFormula.or φ ψ, env => evalQF φ env || evalQF ψ env
  | existsVar _, _ => false
  | forallVar _, _ => false

lemma evalQF_eq_true_iff {n : ℕ} {φ : PresburgerFormula n} (hqf : IsQuantifierFree φ)
    (env : Fin n → ℤ) :
    evalQF φ env = true ↔ eval φ env := by
  induction φ with
  | leAtom c b => simp [evalQF]
  | dvdAtom m hm c b => simp [evalQF]
  | top => simp [evalQF]
  | bot => simp [evalQF]
  | not φ ih =>
    simp only [evalQF, eval, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih hqf]
  | and φ ψ ih₁ ih₂ => simp [evalQF, ih₁ hqf.1, ih₂ hqf.2]
  | or φ ψ ih₁ ih₂ => simp [evalQF, ih₁ hqf.1, ih₂ hqf.2]
  | existsVar _ | forallVar _ => exact False.elim hqf

/-- Number of free parameter variables `(N_τ)_{τ ⊆ Fin s}` and `ℓ`. -/
abbrev coverNumParams (s : ℕ) : ℕ := Fintype.card (Finset (Fin s)) + 1

lemma coverNumParams_def (s : ℕ) : coverNumParams s = Fintype.card (Finset (Fin s)) + 1 := rfl

/-- Number of array variables `(x_{τ, i})_{τ ⊆ Fin s, i < k}` for a single word description. -/
abbrev coverNumArray (s k : ℕ) : ℕ := Fintype.card (Finset (Fin s) × Fin k)

/-- Canonical equivalence indexing `Finset (Fin s)`. -/
noncomputable def coverTypeEquiv (s : ℕ) : Fin (Fintype.card (Finset (Fin s))) ≃ Finset (Fin s) :=
  (Fintype.equivFin (Finset (Fin s))).symm

/-- Canonical equivalence indexing `Finset (Fin s) × Fin k`. -/
noncomputable def coverArrayEquiv (s k : ℕ) : Fin (coverNumArray s k) ≃ Finset (Fin s) × Fin k :=
  (Fintype.equivFin (Finset (Fin s) × Fin k)).symm

/-- The realization predicate $R(\mathbf x, \mathbf N)$ in `\eqref{rec:presburger}`:
$x_{\tau i} \ge 0$ for all $\tau, i$, and $\sum_i x_{\tau i} = N_\tau$ for all $\tau$. -/
noncomputable def coverRealizeFormula (s k : ℕ) :
    PresburgerFormula (coverNumArray s k + coverNumParams s) :=
  let eτ := coverTypeEquiv s
  let eArr := coverArrayEquiv s k
  let nonnegAtoms : List (PresburgerFormula (coverNumArray s k + coverNumParams s)) :=
    (List.finRange (coverNumArray s k)).map fun idx ↦
      geAtom (Pi.single (Fin.castAdd (coverNumParams s) idx) 1) 0
  let sumAtoms : List (PresburgerFormula (coverNumArray s k + coverNumParams s)) :=
    (List.finRange (Fintype.card (Finset (Fin s)))).map fun tidx ↦
      let τ := eτ tidx
      eqAtom
        (Fin.addCases
          (fun idx ↦ if (eArr idx).1 = τ then 1 else 0)
          (fun p ↦ if p = Fin.castSucc tidx then -1 else 0))
        0
  conjList (nonnegAtoms ++ sumAtoms)

private lemma sum_array_coord_fst {s k : ℕ} (x : Fin (coverNumArray s k) → ℤ)
    (τ : Finset (Fin s)) :
    (∑ idx : Fin (coverNumArray s k),
      if (coverArrayEquiv s k idx).1 = τ then x idx else 0) =
      ∑ i : Fin k, x ((coverArrayEquiv s k).symm (τ, i)) := by
  rw [← Equiv.sum_comp (coverArrayEquiv s k).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type (fun p : Finset (Fin s) × Fin k ↦
    if p.1 = τ then x ((coverArrayEquiv s k).symm p) else 0), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq' univ τ (fun τ' ↦ x ((coverArrayEquiv s k).symm (τ', i)))]
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma sum_array_coord_snd {s k : ℕ} (x : Fin (coverNumArray s k) → ℤ) (i : Fin k) :
    (∑ idx : Fin (coverNumArray s k),
      if (coverArrayEquiv s k idx).2 = i then x idx else 0) =
      ∑ τ : Finset (Fin s), x ((coverArrayEquiv s k).symm (τ, i)) := by
  rw [← Equiv.sum_comp (coverArrayEquiv s k).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type (fun p : Finset (Fin s) × Fin k ↦
    if p.2 = i then x ((coverArrayEquiv s k).symm p) else 0)]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_ite_eq' univ i (fun i' ↦ x ((coverArrayEquiv s k).symm (τ, i')))]
  simp only [Finset.mem_univ, ↓reduceIte]

lemma eval_coverRealizeFormula_iff (s k : ℕ)
    (x : Fin (coverNumArray s k) → ℤ) (N : Finset (Fin s) → ℤ) (ell : ℤ) :
    let eτ := coverTypeEquiv s
    let eArr := coverArrayEquiv s k
    let penv : Fin (coverNumParams s) → ℤ := Fin.lastCases ell fun tidx ↦ N (eτ tidx)
    eval (coverRealizeFormula s k) (Fin.append x penv) ↔
      (∀ τ i, 0 ≤ x (eArr.symm (τ, i))) ∧
      (∀ τ : Finset (Fin s), ∑ i : Fin k, x (eArr.symm (τ, i)) = N τ) := by
  intro eτ eArr penv
  simp only [coverRealizeFormula, eval_conjList, List.mem_append, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨fun τ i ↦ ?_, fun τ ↦ ?_⟩
    · have h1 := h _ (Or.inl ⟨eArr.symm (τ, i), rfl⟩)
      rw [eval_geAtom, Finset.sum_eq_single (Fin.castAdd (coverNumParams s) (eArr.symm (τ, i)))]
        at h1
      · simpa [Fin.append_left] using h1
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact (hnot (mem_univ _)).elim
    · have h2 := h _ (Or.inr ⟨eτ.symm τ, rfl⟩)
      rw [eval_eqAtom] at h2
      simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h2
      have hpval : penv (Fin.castSucc (eτ.symm τ)) = N τ := by
        simp [penv, eτ.apply_symm_apply]
      rw [sum_array_coord_fst, hpval] at h2
      dsimp only [eτ, eArr] at h2 ⊢
      simp only [Equiv.apply_symm_apply] at h2
      linarith
  · rintro ⟨hx0, hxsum⟩ φ (⟨idx, rfl⟩ | ⟨tidx, rfl⟩)
    · rw [eval_geAtom, Finset.sum_eq_single (Fin.castAdd (coverNumParams s) idx)]
      · simpa [Fin.append_left] using hx0 (eArr idx).1 (eArr idx).2
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact (hnot (mem_univ _)).elim
    · rw [eval_eqAtom]
      simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hpval : penv (Fin.castSucc tidx) = N (eτ tidx) := by simp [penv]
      rw [sum_array_coord_fst, hpval, hxsum (eτ tidx)]
      ring

/-- The properness predicate $P_a(\mathbf x)$ in `\eqref{rec:presburger}`: `a` is a proper
coloring of `G[U]` (encoded via `adjU : Fin s → Fin s → Bool`), and $x_{\tau i} = 0$ whenever
$i \in a(\tau)$. -/
noncomputable def coverProperFormula (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (a : Fin s → Fin k) : PresburgerFormula (coverNumArray s k) :=
  let eArr := coverArrayEquiv s k
  if ∀ u v : Fin s, adjU u v = true → a u ≠ a v then
    let zeroAtoms : List (PresburgerFormula (coverNumArray s k)) :=
      (List.finRange (coverNumArray s k)).filterMap fun idx ↦
        let p := eArr idx
        if ∃ u ∈ p.1, a u = p.2 then some (eqAtom (Pi.single idx 1) 0) else none
    conjList zeroAtoms
  else bot

lemma eval_coverProperFormula_iff (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (a : Fin s → Fin k) (x : Fin (coverNumArray s k) → ℤ) :
    let eArr := coverArrayEquiv s k
    eval (coverProperFormula s k adjU a) x ↔
      (∀ u v : Fin s, adjU u v = true → a u ≠ a v) ∧
      (∀ (τ : Finset (Fin s)) (i : Fin k), (∃ u ∈ τ, a u = i) → x (eArr.symm (τ, i)) = 0) := by
  intro eArr
  dsimp only [coverProperFormula]
  split_ifs with hprop
  · simp only [eval_conjList, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · intro h
      refine ⟨hprop, fun τ i hmem ↦ ?_⟩
      have hmem' : ∃ u ∈ (coverArrayEquiv s k (eArr.symm (τ, i))).1,
          a u = (coverArrayEquiv s k (eArr.symm (τ, i))).2 := by
        simpa [eArr, Equiv.apply_symm_apply] using hmem
      have h1 := h (eqAtom (Pi.single (eArr.symm (τ, i)) 1) 0)
        ⟨eArr.symm (τ, i), by simp only [hmem', ↓reduceIte]⟩
      rw [eval_eqAtom, Finset.sum_eq_single (eArr.symm (τ, i))] at h1
      · simpa using h1
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact (hnot (mem_univ _)).elim
    · rintro ⟨_, hx0⟩ φ ⟨idx, hφ⟩
      split_ifs at hφ with hmem
      cases Option.some.inj hφ
      rw [eval_eqAtom, Finset.sum_eq_single idx]
      · simpa using hx0 (eArr idx).1 (eArr idx).2 hmem
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact (hnot (mem_univ _)).elim
  · simp [hprop]

/-- Profile equality predicate $\boldsymbol\mu(b, \mathbf y) = \boldsymbol\mu(a, \mathbf z)$
for core maps `b, a : Fin s → Fin k` and arrays `y, z`. -/
noncomputable def coverProfileEqFormula (s k : ℕ) (b a : Fin s → Fin k) :
    PresburgerFormula (coverNumArray s k + coverNumArray s k) :=
  let eArr := coverArrayEquiv s k
  conjList ((List.finRange k).map fun i : Fin k ↦
    let cb : ℤ := (#(univ.filter fun u : Fin s ↦ b u = i) : ℤ)
    let ca : ℤ := (#(univ.filter fun u : Fin s ↦ a u = i) : ℤ)
    eqAtom
      (Fin.addCases
        (fun idx ↦ if (eArr idx).2 = i then 1 else 0)
        (fun idx ↦ if (eArr idx).2 = i then -1 else 0))
      (ca - cb))

lemma eval_coverProfileEqFormula_iff (s k : ℕ) (b a : Fin s → Fin k)
    (y z : Fin (coverNumArray s k) → ℤ) :
    let eArr := coverArrayEquiv s k
    eval (coverProfileEqFormula s k b a) (Fin.append y z) ↔
      ∀ i : Fin k,
        (#(univ.filter fun u : Fin s ↦ b u = i) : ℤ) +
          ∑ τ : Finset (Fin s), y (eArr.symm (τ, i)) =
        (#(univ.filter fun u : Fin s ↦ a u = i) : ℤ) +
          ∑ τ : Finset (Fin s), z (eArr.symm (τ, i)) := by
  intro eArr
  simp only [coverProfileEqFormula, eval_conjList, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h i
    have hi := h _ ⟨i, rfl⟩
    rw [eval_eqAtom] at hi
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
      Fin.append_right, ite_mul, one_mul, neg_mul, zero_mul] at hi
    rw [sum_array_coord_snd, sum_array_coord_snd, Finset.sum_neg_distrib] at hi
    dsimp only [eArr] at *
    linarith
  · intro h _ hφ
    rcases hφ with ⟨i, rfl⟩
    rw [eval_eqAtom]
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
      Fin.append_right, ite_mul, one_mul, neg_mul, zero_mul]
    rw [sum_array_coord_snd, sum_array_coord_snd, Finset.sum_neg_distrib]
    have hi := h i
    dsimp only [eArr] at *
    linarith

/-- The source-feasibility formula $A_{c, a}(\mathbf x, \mathbf z, \mathbf N)$ in
`\eqref{rec:presburger}` over variables `(x, z, N, ℓ)`. -/
noncomputable def coverSourceFeasFormula (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (c a : Fin s → Fin k) :
    PresburgerFormula (coverNumArray s k + (coverNumArray s k + coverNumParams s)) :=
  let fRx := reindex (Fin.addCases
    (motive := fun _ ↦ Fin (coverNumArray s k + (coverNumArray s k + coverNumParams s)))
    (Fin.castAdd (coverNumArray s k + coverNumParams s))
    (fun p ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k) p)))
    (coverRealizeFormula s k)
  let fPc := reindex (fun idx ↦ Fin.castAdd (coverNumArray s k + coverNumParams s) idx)
    (coverProperFormula s k adjU c)
  let fRz := reindex (fun idx ↦ Fin.natAdd (coverNumArray s k) idx)
    (coverRealizeFormula s k)
  let fProf := reindex (Fin.addCases
    (motive := fun _ ↦ Fin (coverNumArray s k + (coverNumArray s k + coverNumParams s)))
    (fun idx ↦ Fin.castAdd (coverNumArray s k + coverNumParams s) idx)
    (fun idx ↦ Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) idx)))
    (coverProfileEqFormula s k c a)
  conjList [fRx, fPc, fRz, fProf]

lemma eval_coverSourceFeasFormula_iff (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (c a : Fin s → Fin k) (x z : Fin (coverNumArray s k) → ℤ)
    (N : Finset (Fin s) → ℤ) (ell : ℤ) :
    let eτ := coverTypeEquiv s
    let eArr := coverArrayEquiv s k
    let penv : Fin (coverNumParams s) → ℤ := Fin.lastCases ell fun tidx ↦ N (eτ tidx)
    eval (coverSourceFeasFormula s k adjU c a) (Fin.append x (Fin.append z penv)) ↔
      ((∀ τ i, 0 ≤ x (eArr.symm (τ, i))) ∧
       (∀ τ : Finset (Fin s), ∑ i : Fin k, x (eArr.symm (τ, i)) = N τ)) ∧
      ((∀ u v : Fin s, adjU u v = true → c u ≠ c v) ∧
       (∀ (τ : Finset (Fin s)) (i : Fin k), (∃ u ∈ τ, c u = i) → x (eArr.symm (τ, i)) = 0)) ∧
      ((∀ τ i, 0 ≤ z (eArr.symm (τ, i))) ∧
       (∀ τ : Finset (Fin s), ∑ i : Fin k, z (eArr.symm (τ, i)) = N τ)) ∧
      (∀ i : Fin k,
        (#(univ.filter fun u : Fin s ↦ c u = i) : ℤ) +
          ∑ τ : Finset (Fin s), x (eArr.symm (τ, i)) =
        (#(univ.filter fun u : Fin s ↦ a u = i) : ℤ) +
          ∑ τ : Finset (Fin s), z (eArr.symm (τ, i))) := by
  intro eτ eArr penv
  dsimp only [coverSourceFeasFormula]
  simp only [eval_conjList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    eval_reindex]
  have h1 : (fun idx : Fin (coverNumArray s k + coverNumParams s) ↦
      (Fin.append x (Fin.append z penv))
        ((Fin.addCases
          (motive := fun _ ↦ Fin (coverNumArray s k + (coverNumArray s k + coverNumParams s)))
          (Fin.castAdd (coverNumArray s k + coverNumParams s))
          (fun p ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k) p))) idx)) =
      Fin.append x penv := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun p ↦ ?_) idx
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  have h2 : (fun idx : Fin (coverNumArray s k) ↦
      (Fin.append x (Fin.append z penv)) (Fin.castAdd (coverNumArray s k + coverNumParams s) idx)) =
      x := by ext idx; simp [Fin.append_left]
  have h3 : (fun idx : Fin (coverNumArray s k + coverNumParams s) ↦
      (Fin.append x (Fin.append z penv)) (Fin.natAdd (coverNumArray s k) idx)) =
      Fin.append z penv := by ext idx; simp [Fin.append_right]
  have h4 : (fun idx : Fin (coverNumArray s k + coverNumArray s k) ↦
      (Fin.append x (Fin.append z penv))
        ((Fin.addCases
          (motive := fun _ ↦ Fin (coverNumArray s k + (coverNumArray s k + coverNumParams s)))
          (fun i ↦ Fin.castAdd (coverNumArray s k + coverNumParams s) i)
          (fun i ↦ Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) i))) idx)) =
      Fin.append x z := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
    · simp only [Fin.addCases_left, Fin.append_left]
    · simp only [Fin.addCases_right, Fin.append_right, Fin.append_left]
  rw [h1, h2, h3, h4]
  exact and_congr (eval_coverRealizeFormula_iff s k x N ell)
    (and_congr (eval_coverProperFormula_iff s k adjU c x)
      (and_congr (eval_coverRealizeFormula_iff s k z N ell)
        (eval_coverProfileEqFormula_iff s k c a x z)))

/-- The Hamming-distance threshold atom in `\eqref{rec:presburger}` over variables
`(h, y, x, z, N, ℓ)`. -/
noncomputable def coverDistFormula (s k : ℕ) (a b : Fin s → Fin k) :
    PresburgerFormula
      (coverNumArray s k + (coverNumArray s k +
        (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
  let idxH : Fin (coverNumArray s k) → Fin (coverNumArray s k + (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
    fun i ↦ Fin.castAdd (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s))) i
  let idxP : Fin (coverNumParams s) → Fin (coverNumArray s k + (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
    fun p ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
      (Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k) p)))
  let dU : ℤ := (#(univ.filter fun u : Fin s ↦ a u ≠ b u) : ℤ)
  leAtom
    (fun j ↦
      (if ∃ p : Fin (Fintype.card (Finset (Fin s))), j = idxP (Fin.castSucc p) then 1 else 0) +
      (if ∃ i : Fin (coverNumArray s k), j = idxH i then -1 else 0) +
      (if j = idxP (Fin.last _) then -1 else 0))
    (-dU)

lemma eval_coverDistFormula_iff (s k : ℕ) (a b : Fin s → Fin k)
    (h y x z : Fin (coverNumArray s k) → ℤ)
    (N : Finset (Fin s) → ℤ) (ell : ℤ) :
    let eτ := coverTypeEquiv s
    let eArr := coverArrayEquiv s k
    let penv : Fin (coverNumParams s) → ℤ := Fin.lastCases ell fun tidx ↦ N (eτ tidx)
    eval (coverDistFormula s k a b)
      (Fin.append h (Fin.append y (Fin.append x (Fin.append z penv)))) ↔
      (#(univ.filter fun u : Fin s ↦ a u ≠ b u) : ℤ) +
        (∑ τ : Finset (Fin s), N τ) -
        (∑ τ : Finset (Fin s), ∑ i : Fin k, h (eArr.symm (τ, i))) ≤ ell := by
  intro eτ eArr penv
  let bigEnv := Fin.append h (Fin.append y (Fin.append x (Fin.append z penv)))
  change eval (coverDistFormula s k a b) bigEnv ↔ _
  dsimp only [coverDistFormula]
  rw [eval_leAtom]
  let idxH : Fin (coverNumArray s k) → _ := fun i ↦
    Fin.castAdd (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s))) i
  let idxP : Fin (coverNumParams s) → _ := fun p ↦
    Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
      (Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k) p)))
  have hsum_P : (∑ j, (if ∃ p : Fin (Fintype.card (Finset (Fin s))),
      j = idxP (Fin.castSucc p) then (1 : ℤ) else 0) * bigEnv j) =
      ∑ τ : Finset (Fin s), N τ := by
    have hinj : Function.Injective (fun p : Fin (Fintype.card (Finset (Fin s))) ↦
        idxP (Fin.castSucc p)) := fun p₁ p₂ hp ↦ by
      have hval : (idxP (Fin.castSucc p₁)).1 = (idxP (Fin.castSucc p₂)).1 := congrArg Fin.val hp
      simp only [idxP, Fin.val_natAdd, Fin.val_castSucc] at hval
      exact Fin.ext (by omega)
    have hrew : (∑ j, (if ∃ p : Fin (Fintype.card (Finset (Fin s))),
        j = idxP (Fin.castSucc p) then (1 : ℤ) else 0) * bigEnv j) =
        ∑ p : Fin (Fintype.card (Finset (Fin s))), bigEnv (idxP (Fin.castSucc p)) := by
      rw [← Finset.sum_image (f := bigEnv) (g := fun p ↦ idxP (Fin.castSucc p)) (s := univ)
        (fun _ _ _ _ h ↦ hinj h)]
      rw [← Finset.sum_subset (subset_univ _) fun j _ hj ↦ ?_]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases mem_image.mp hj with ⟨p, _, rfl⟩
        simp only [ite_mul, one_mul, zero_mul, ite_eq_left_iff]
        intro hnot
        exact absurd ⟨p, rfl⟩ hnot
      · have hnex : ∀ p', j ≠ idxP (Fin.castSucc p') := fun p' hp' ↦
          hj (mem_image.mpr ⟨p', mem_univ _, hp'.symm⟩)
        simp [hnex]
    rw [hrew, ← Equiv.sum_comp eτ.symm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [idxP, bigEnv, penv, Fin.append_right, eτ.apply_symm_apply]
  have hsum_H : (∑ j, (if ∃ i : Fin (coverNumArray s k), j = idxH i then (-1 : ℤ) else 0) *
      bigEnv j) = -(∑ τ : Finset (Fin s), ∑ i : Fin k, h (eArr.symm (τ, i))) := by
    have hinj : Function.Injective idxH := fun i₁ i₂ hp ↦ Fin.ext (by
      have hval : (idxH i₁).1 = (idxH i₂).1 := congrArg Fin.val hp
      simpa [idxH] using hval)
    have hrew : (∑ j, (if ∃ i : Fin (coverNumArray s k), j = idxH i then (-1 : ℤ) else 0) *
        bigEnv j) = ∑ i : Fin (coverNumArray s k), -bigEnv (idxH i) := by
      rw [← Finset.sum_image (f := fun j ↦ -bigEnv j) (g := idxH) (s := univ)
        (fun _ _ _ _ h ↦ hinj h)]
      rw [← Finset.sum_subset (subset_univ _) fun j _ hj ↦ ?_]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases mem_image.mp hj with ⟨i, _, rfl⟩
        simp only [ite_mul, neg_mul, one_mul, zero_mul, ite_eq_left_iff]
        intro hnot
        exact absurd ⟨i, rfl⟩ hnot
      · have hnex : ∀ i', j ≠ idxH i' := fun i' hp' ↦
          hj (mem_image.mpr ⟨i', mem_univ _, hp'.symm⟩)
        simp [hnex]
    dsimp only [eArr]
    rw [hrew, Finset.sum_neg_distrib, ← Equiv.sum_comp (coverArrayEquiv s k).symm]
    rw [Fintype.sum_prod_type (fun p : Finset (Fin s) × Fin k ↦
      bigEnv (idxH ((coverArrayEquiv s k).symm p)))]
    simp [idxH, bigEnv, Fin.append_left]
  have hsum_L : (∑ j, (if j = idxP (Fin.last _) then (-1 : ℤ) else 0) * bigEnv j) = -ell := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, neg_mul, one_mul,
      idxP, coverNumParams, bigEnv, penv, Fin.append_right, Fin.lastCases_last]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hsum_P, hsum_H, hsum_L]
  omega

/-- The target-repair formula $T_{a, b}(\mathbf z, \mathbf y, \mathbf h; \mathbf N, \ell)$ in
`\eqref{rec:presburger}` (with optional profile equality flag `sameProf : Bool`) over variables
`(h, y, x, z, N, ℓ)`. -/
noncomputable def coverTargetFormula (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (sameProf : Bool) (a b : Fin s → Fin k) :
    PresburgerFormula
      (coverNumArray s k + (coverNumArray s k +
        (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
  let idxH : Fin (coverNumArray s k) → Fin (coverNumArray s k + (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
    fun i ↦ Fin.castAdd (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s))) i
  let idxY : Fin (coverNumArray s k) → Fin (coverNumArray s k + (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
    fun i ↦ Fin.natAdd (coverNumArray s k)
      (Fin.castAdd (coverNumArray s k + (coverNumArray s k + coverNumParams s)) i)
  let idxZ : Fin (coverNumArray s k) → Fin (coverNumArray s k + (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
    fun i ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
      (Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) i)))
  let idxP : Fin (coverNumParams s) → Fin (coverNumArray s k + (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s)))) :=
    fun p ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
      (Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k) p)))
  let fRy := reindex (Fin.addCases idxY idxP) (coverRealizeFormula s k)
  let fPb := reindex idxY (coverProperFormula s k adjU b)
  let fProf := if sameProf then
    reindex (Fin.addCases idxY idxZ) (coverProfileEqFormula s k b a)
    else top
  let hBounds : List (PresburgerFormula (coverNumArray s k + (coverNumArray s k +
      (coverNumArray s k + (coverNumArray s k + coverNumParams s))))) :=
    (List.finRange (coverNumArray s k)).flatMap fun i ↦
      [geAtom (Pi.single (idxH i) (1 : ℤ)) 0,
       leAtom (Pi.single (idxH i) (1 : ℤ) - Pi.single (idxZ i) (1 : ℤ)) 0,
       leAtom (Pi.single (idxH i) (1 : ℤ) - Pi.single (idxY i) (1 : ℤ)) 0]
  conjList ([fRy, fPb, fProf, coverDistFormula s k a b] ++ hBounds)

lemma eval_coverTargetFormula_iff (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (sameProf : Bool) (a b : Fin s → Fin k)
    (h y x z : Fin (coverNumArray s k) → ℤ)
    (N : Finset (Fin s) → ℤ) (ell : ℤ) :
    let eτ := coverTypeEquiv s
    let eArr := coverArrayEquiv s k
    let penv : Fin (coverNumParams s) → ℤ := Fin.lastCases ell fun tidx ↦ N (eτ tidx)
    eval (coverTargetFormula s k adjU sameProf a b)
      (Fin.append h (Fin.append y (Fin.append x (Fin.append z penv)))) ↔
      ((∀ τ i, 0 ≤ y (eArr.symm (τ, i))) ∧
       (∀ τ : Finset (Fin s), ∑ i : Fin k, y (eArr.symm (τ, i)) = N τ)) ∧
      ((∀ u v : Fin s, adjU u v = true → b u ≠ b v) ∧
       (∀ (τ : Finset (Fin s)) (i : Fin k), (∃ u ∈ τ, b u = i) → y (eArr.symm (τ, i)) = 0)) ∧
      (sameProf = true → ∀ i : Fin k,
        (#(univ.filter fun u : Fin s ↦ b u = i) : ℤ) +
          ∑ τ : Finset (Fin s), y (eArr.symm (τ, i)) =
        (#(univ.filter fun u : Fin s ↦ a u = i) : ℤ) +
          ∑ τ : Finset (Fin s), z (eArr.symm (τ, i))) ∧
      (∀ τ i, 0 ≤ h (eArr.symm (τ, i)) ∧
        h (eArr.symm (τ, i)) ≤ z (eArr.symm (τ, i)) ∧
        h (eArr.symm (τ, i)) ≤ y (eArr.symm (τ, i))) ∧
      (#(univ.filter fun u : Fin s ↦ a u ≠ b u) : ℤ) +
        (∑ τ : Finset (Fin s), N τ) -
        (∑ τ : Finset (Fin s), ∑ i : Fin k, h (eArr.symm (τ, i))) ≤ ell := by
  intro eτ eArr penv
  let bigEnv := Fin.append h (Fin.append y (Fin.append x (Fin.append z penv)))
  change eval (coverTargetFormula s k adjU sameProf a b) bigEnv ↔ _
  dsimp only [coverTargetFormula]
  simp only [eval_conjList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  have hY : (fun idx ↦ bigEnv (Fin.addCases
      (fun i ↦ Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumArray s k +
        (coverNumArray s k + coverNumParams s)) i))
      (fun p ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
        (Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k) p)))) idx)) =
      Fin.append y penv := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [bigEnv, Fin.append_left, Fin.append_right]
    · intro p; simp [bigEnv, Fin.append_right]
  have hYonly : (fun i ↦ bigEnv (Fin.natAdd (coverNumArray s k)
      (Fin.castAdd (coverNumArray s k + (coverNumArray s k + coverNumParams s)) i))) = y := by
    ext i; simp [bigEnv, Fin.append_left, Fin.append_right]
  have hYZ : (fun idx ↦ bigEnv (Fin.addCases
      (fun i ↦ Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumArray s k +
        (coverNumArray s k + coverNumParams s)) i))
      (fun i ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
        (Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) i)))) idx)) =
      Fin.append y z := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp only [Fin.addCases_left, bigEnv, Fin.append_right, Fin.append_left]
    · intro i; simp only [Fin.addCases_right, bigEnv, Fin.append_right, Fin.append_left]
  have hProf_iff : eval (if sameProf then
      reindex (Fin.addCases
        (fun i ↦ Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumArray s k +
          (coverNumArray s k + coverNumParams s)) i))
        (fun i ↦ Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
          (Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) i)))))
        (coverProfileEqFormula s k b a)
      else top) bigEnv ↔
      (sameProf = true → ∀ i : Fin k,
        (#(univ.filter fun u : Fin s ↦ b u = i) : ℤ) +
          ∑ τ : Finset (Fin s), y (eArr.symm (τ, i)) =
        (#(univ.filter fun u : Fin s ↦ a u = i) : ℤ) +
          ∑ τ : Finset (Fin s), z (eArr.symm (τ, i))) := by
    cases sameProf
    · simp
    · simp only [↓reduceIte, eval_reindex, hYZ, eval_coverProfileEqFormula_iff, true_implies]
      rfl
  have hBounds_iff : (∀ φ ∈ ((List.finRange (coverNumArray s k)).flatMap fun i ↦
      [geAtom (Pi.single (Fin.castAdd (coverNumArray s k +
        (coverNumArray s k + (coverNumArray s k + coverNumParams s))) i) (1 : ℤ)) 0,
       leAtom (Pi.single (Fin.castAdd (coverNumArray s k +
         (coverNumArray s k + (coverNumArray s k + coverNumParams s))) i) (1 : ℤ) -
         Pi.single (Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
           (Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) i)))) (1 : ℤ)) 0,
       leAtom (Pi.single (Fin.castAdd (coverNumArray s k +
         (coverNumArray s k + (coverNumArray s k + coverNumParams s))) i) (1 : ℤ) -
         Pi.single (Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumArray s k +
           (coverNumArray s k + coverNumParams s)) i)) (1 : ℤ)) 0]),
      eval φ bigEnv) ↔
      (∀ τ i, 0 ≤ h (eArr.symm (τ, i)) ∧
        h (eArr.symm (τ, i)) ≤ z (eArr.symm (τ, i)) ∧
        h (eArr.symm (τ, i)) ≤ y (eArr.symm (τ, i))) := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · intro hb τ i
      let idx := eArr.symm (τ, i)
      let iH := Fin.castAdd (coverNumArray s k +
        (coverNumArray s k + (coverNumArray s k + coverNumParams s))) idx
      let iZ := Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
        (Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) idx)))
      let iY := Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumArray s k +
        (coverNumArray s k + coverNumParams s)) idx)
      have h0 := hb _ ⟨idx, Or.inl rfl⟩
      have h1 := hb _ ⟨idx, Or.inr (Or.inl rfl)⟩
      have h2 := hb _ ⟨idx, Or.inr (Or.inr rfl)⟩
      rw [eval_geAtom, Finset.sum_eq_single iH] at h0
      · rw [eval_leAtom] at h1 h2
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h1 h2
        rw [Finset.sum_eq_single iH, Finset.sum_eq_single iZ] at h1
        · rw [Finset.sum_eq_single iH, Finset.sum_eq_single iY] at h2
          · simp only [iH, iZ, iY, Pi.single_eq_same, one_mul, bigEnv,
              Fin.append_left, Fin.append_right] at h0 h1 h2
            refine ⟨by linarith, by linarith, by linarith⟩
          · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iY), zero_mul]
          · intro hn; exact (hn (mem_univ _)).elim
          · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iH), zero_mul]
          · intro hn; exact (hn (mem_univ _)).elim
        · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iZ), zero_mul]
        · intro hn; exact (hn (mem_univ _)).elim
        · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iH), zero_mul]
        · intro hn; exact (hn (mem_univ _)).elim
      · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iH), zero_mul]
      · intro hn; exact (hn (mem_univ _)).elim
    · rintro hb φ ⟨idx, rfl | rfl | rfl⟩
      · let iH := Fin.castAdd (coverNumArray s k +
          (coverNumArray s k + (coverNumArray s k + coverNumParams s))) idx
        rw [eval_geAtom, Finset.sum_eq_single iH]
        · have := (hb (eArr idx).1 (eArr idx).2).1
          simpa [iH, bigEnv, Fin.append_left] using this
        · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iH), zero_mul]
        · intro hn; exact (hn (mem_univ _)).elim
      · let iH := Fin.castAdd (coverNumArray s k +
          (coverNumArray s k + (coverNumArray s k + coverNumParams s))) idx
        let iZ := Fin.natAdd (coverNumArray s k) (Fin.natAdd (coverNumArray s k)
          (Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumParams s) idx)))
        rw [eval_leAtom]
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single iH, Finset.sum_eq_single iZ]
        · have := (hb (eArr idx).1 (eArr idx).2).2.1
          simp only [iH, iZ, Pi.single_eq_same, one_mul, bigEnv, Fin.append_left, Fin.append_right]
          simp only [eArr, Prod.mk.eta, Equiv.symm_apply_apply] at this
          linarith
        · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iZ), zero_mul]
        · intro hn; exact (hn (mem_univ _)).elim
        · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iH), zero_mul]
        · intro hn; exact (hn (mem_univ _)).elim
      · let iH := Fin.castAdd (coverNumArray s k +
          (coverNumArray s k + (coverNumArray s k + coverNumParams s))) idx
        let iY := Fin.natAdd (coverNumArray s k) (Fin.castAdd (coverNumArray s k +
          (coverNumArray s k + coverNumParams s)) idx)
        rw [eval_leAtom]
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single iH, Finset.sum_eq_single iY]
        · have := (hb (eArr idx).1 (eArr idx).2).2.2
          simp only [iH, iY, Pi.single_eq_same, one_mul, bigEnv, Fin.append_left, Fin.append_right]
          simp only [eArr, Prod.mk.eta, Equiv.symm_apply_apply] at this
          linarith
        · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iY), zero_mul]
        · intro hn; exact (hn (mem_univ _)).elim
        · intro j _ hj; rw [Pi.single_eq_of_ne (hj : j ≠ iH), zero_mul]
        · intro hn; exact (hn (mem_univ _)).elim
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hall _ (Or.inl (Or.inl rfl))
      rw [eval_reindex, hY] at h1
      exact (eval_coverRealizeFormula_iff s k y N ell).mp h1
    · have h2 := hall _ (Or.inl (Or.inr (Or.inl rfl)))
      rw [eval_reindex, hYonly] at h2
      exact (eval_coverProperFormula_iff s k adjU b y).mp h2
    · exact hProf_iff.mp (hall _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    · exact hBounds_iff.mp fun φ hφ ↦ hall φ (Or.inr hφ)
    · exact (eval_coverDistFormula_iff s k a b h y x z N ell).mp
        (hall _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ φ ((rfl | rfl | rfl | rfl) | hφ)
    · rw [eval_reindex, hY]; exact (eval_coverRealizeFormula_iff s k y N ell).mpr h1
    · rw [eval_reindex, hYonly]; exact (eval_coverProperFormula_iff s k adjU b y).mpr h2
    · exact hProf_iff.mpr h3
    · exact (eval_coverDistFormula_iff s k a b h y x z N ell).mpr h5
    · exact hBounds_iff.mpr h4 φ hφ

/-- The full parameterized Presburger formula `\eqref{rec:presburger}` (with flag `sameProf = true`
for ordinary villainy $B(G) \le \ell$ and `sameProf = false` for weak villainy
$B_{\mathrm w}(G) \le \ell$), leaving the type-size vector $\mathbf N$ and threshold $\ell$ as free
variables. -/
noncomputable def coverParamFormula (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (sameProf : Bool) : PresburgerFormula (coverNumParams s) :=
  let nA := coverNumArray s k
  let cores := allFinFuncs s k
  conjList (cores.flatMap fun c ↦ cores.map fun a ↦
    forallVars nA (forallVars nA (imp
      (coverSourceFeasFormula s k adjU c a)
      (disjList (cores.map fun b ↦
        existsVars nA (existsVars nA (coverTargetFormula s k adjU sameProf a b)))))))

lemma eval_coverParamFormula_iff (s k : ℕ) (adjU : Fin s → Fin s → Bool)
    (sameProf : Bool) (N : Finset (Fin s) → ℤ) (ell : ℤ) :
    eval (coverParamFormula s k adjU sameProf)
      (Fin.lastCases ell fun tidx ↦ N (coverTypeEquiv s tidx)) ↔
      ∀ (c a : Fin s → Fin k) (x z : Fin (coverNumArray s k) → ℤ),
        eval (coverSourceFeasFormula s k adjU c a)
          (Fin.append x (Fin.append z (Fin.lastCases ell fun tidx ↦ N (coverTypeEquiv s tidx)))) →
        ∃ (b : Fin s → Fin k) (y h : Fin (coverNumArray s k) → ℤ),
          eval (coverTargetFormula s k adjU sameProf a b)
            (Fin.append h (Fin.append y (Fin.append x
              (Fin.append z (Fin.lastCases ell fun tidx ↦ N (coverTypeEquiv s tidx)))))) := by
  simp only [coverParamFormula, eval_conjList, List.mem_flatMap, List.mem_map]
  constructor
  · intro hall c a x z hsrc
    have h1 := hall _ ⟨c, mem_allFinFuncs c, a, mem_allFinFuncs a, rfl⟩
    rw [eval_forallVars] at h1
    have h2 := h1 z
    rw [eval_forallVars] at h2
    have h3 := h2 x
    rw [eval_imp] at h3
    have h4 := h3 hsrc
    rw [eval_disjList] at h4
    rcases h4 with ⟨_, hmem_b, h5⟩
    rcases List.mem_map.mp hmem_b with ⟨b, _, rfl⟩
    rw [eval_existsVars] at h5
    rcases h5 with ⟨y, h6⟩
    rw [eval_existsVars] at h6
    rcases h6 with ⟨h, htgt⟩
    exact ⟨b, y, h, htgt⟩
  · rintro hall _ ⟨c, _, a, _, rfl⟩
    rw [eval_forallVars]; intro z
    rw [eval_forallVars]; intro x
    rw [eval_imp]; intro hsrc
    rw [eval_disjList]
    obtain ⟨b, y, h, htgt⟩ := hall c a x z hsrc
    refine ⟨_, List.mem_map.mpr ⟨b, mem_allFinFuncs b, rfl⟩, ?_⟩
    rw [eval_existsVars]; refine ⟨y, ?_⟩
    rw [eval_existsVars]; exact ⟨h, htgt⟩

end CoverPresburger

end Papers.arxiv_2610_13556
