module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, J. Shallit,
   "Brown-Gerver-Ramsey Theorems in Small Dimensions", arXiv:2609.20366,
   https://arxiv.org/abs/2609.20366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Computability.AutomaticSequence.UniformMorphism

/-!
# Non-Uniform Word Homomorphisms, Prolongable Fixed Points, Intertwining, and Primitivity

Reusable theory of (possibly non-uniform) word homomorphisms `WordHom α β` over arbitrary
alphabets, non-erasing actions `applyInf` on right-infinite words `ℕ → α` and their block
decompositions, strictly prolongable endomorphisms `IsStrictlyProlongable` with unique fixed
points `fixedPoint`, the intertwining theorem `applyInf_fixedPoint_of_comm` for semi-conjugate
endomorphisms, the bridge from `TauCeti.UniformMorphism`, and the primitivity predicate
`IsPrimitiveMorphism`.

## Main declarations

- `Papers.arxiv_2609_20366.WordHom`, `Papers.arxiv_2609_20366.WordHom.expand`,
  `Papers.arxiv_2609_20366.WordHom.expand_prefix_of_prefix`,
  `Papers.arxiv_2609_20366.WordHom.IsNonerasing`,
  `Papers.arxiv_2609_20366.WordHom.length_le_length_expand`,
  `Papers.arxiv_2609_20366.WordHom.comp`,
  `Papers.arxiv_2609_20366.WordHom.ofFun`: word homomorphisms, expansion monoid action,
  non-erasing condition, composition, and letter-to-letter codings.
- `Papers.arxiv_2609_20366.WordHom.applyInf`,
  `Papers.arxiv_2609_20366.WordHom.getElem_expand_infPrefix`,
  `Papers.arxiv_2609_20366.WordHom.infPrefix_applyInf_length_expand`,
  `Papers.arxiv_2609_20366.WordHom.blockEnd`,
  `Papers.arxiv_2609_20366.WordHom.infSlice_applyInf_block`,
  `Papers.arxiv_2609_20366.WordHom.applyInf_ofFun`,
  `Papers.arxiv_2609_20366.WordHom.applyInf_comp`,
  `Papers.arxiv_2609_20366.WordHom.isFactorOfInf_applyInf_expand`: action of non-erasing
  homomorphisms on right-infinite words, prefix/slice block structure, functoriality, and factor
  preservation.
- `Papers.arxiv_2609_20366.WordHom.iter`,
  `Papers.arxiv_2609_20366.WordHom.IsStrictlyProlongable`,
  `Papers.arxiv_2609_20366.WordHom.fixedPoint`,
  `Papers.arxiv_2609_20366.WordHom.applyInf_fixedPoint`,
  `Papers.arxiv_2609_20366.WordHom.eq_fixedPoint_of_applyInf`,
  `Papers.arxiv_2609_20366.WordHom.applyInf_fixedPoint_of_comm`,
  `Papers.arxiv_2609_20366.WordHom.isFactorOfInf_fixedPoint_iff`: iterated words, prefix
  monotonicity, fixed point existence and uniqueness, and the intertwining theorem.
- `Papers.arxiv_2609_20366.WordHom.ofUniform`,
  `Papers.arxiv_2609_20366.WordHom.ofUniform_isNonerasing`,
  `Papers.arxiv_2609_20366.WordHom.ofUniform_isStrictlyProlongable`,
  `Papers.arxiv_2609_20366.WordHom.fixedPoint_ofUniform_eq`: bridge from
  `TauCeti.UniformMorphism`.
- `Papers.arxiv_2609_20366.WordHom.IsPrimitiveMorphism`,
  `Papers.arxiv_2609_20366.WordHom.fibWordHom`: primitivity of word endomorphisms and the
  Fibonacci morphism witness on `Fin 2`.

## Source correspondence

Supports Sections 3–5 of Stijn Cambie, Erik Kalviainen, and J. Shallit,
*Brown-Gerver-Ramsey Theorems in Small Dimensions* (`shortversion9.tex`):
- Corollary 5 (Section 3): letter-to-letter coding `ofFun` and uniform morphism bridge `ofUniform`.
- Proposition 8 (second proof, Section 4) and Section 5: non-uniform strictly prolongable
  endomorphisms, non-erasing morphisms, block structure `blockEnd` / `infSlice_applyInf_block`,
  intertwining `applyInf_fixedPoint_of_comm`, and primitivity `IsPrimitiveMorphism`.
-/

@[expose] public section

namespace Papers.arxiv_2609_20366

/-- A word homomorphism `List α → List β` specified by its images on single letters. -/
@[ext]
structure WordHom (α β : Type*) where
  /-- The image word of a single letter. -/
  map : α → List β

namespace WordHom

section Basic

variable {α β γ : Type*}

/-- The monoid homomorphism `List α → List β` induced by `h : WordHom α β`. -/
def expand (h : WordHom α β) (w : List α) : List β := w.flatMap h.map

/-- Definitional unfolding of `WordHom.expand`. -/
theorem expand_def (h : WordHom α β) (w : List α) : h.expand w = w.flatMap h.map := rfl

@[simp, grind =]
theorem expand_nil (h : WordHom α β) : h.expand [] = [] := rfl

@[simp, grind =]
theorem expand_cons (h : WordHom α β) (a : α) (w : List α) :
    h.expand (a :: w) = h.map a ++ h.expand w := rfl

theorem expand_singleton (h : WordHom α β) (a : α) : h.expand [a] = h.map a := by simp

@[simp, grind =]
theorem expand_append (h : WordHom α β) (u v : List α) :
    h.expand (u ++ v) = h.expand u ++ h.expand v := by
  simp [expand_def]

/-- Expansion under `h` preserves the prefix relation on finite words. -/
theorem expand_prefix_of_prefix (h : WordHom α β) {u v : List α} (huv : u <+: v) :
    h.expand u <+: h.expand v := by
  rcases huv with ⟨t, rfl⟩
  exact ⟨h.expand t, (h.expand_append u t).symm⟩

/-- Expansion under `h` preserves the infix (factor) relation on finite words. -/
theorem expand_infix_of_infix (h : WordHom α β) {u v : List α} (huv : u <:+: v) :
    h.expand u <:+: h.expand v := by
  rcases huv with ⟨s, t, rfl⟩
  exact ⟨h.expand s, h.expand t, by simp only [expand_append, List.append_assoc]⟩

/-- Iterated expansion distributes over concatenation. -/
theorem expand_iterate_append (φ : WordHom α α) (m : ℕ) (u v : List α) :
    φ.expand^[m] (u ++ v) = φ.expand^[m] u ++ φ.expand^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

/-- A word homomorphism `h` is non-erasing if every single-letter image has positive length. -/
def IsNonerasing (h : WordHom α β) : Prop := ∀ a : α, 0 < (h.map a).length

/-- Definitional unfolding of `WordHom.IsNonerasing`. -/
theorem isNonerasing_def (h : WordHom α β) :
    h.IsNonerasing = ∀ a : α, 0 < (h.map a).length := rfl

@[simp, grind =]
theorem isNonerasing_iff (h : WordHom α β) :
    h.IsNonerasing ↔ ∀ a : α, 0 < (h.map a).length := Iff.rfl

/-- A non-erasing homomorphism never reduces word length. -/
theorem length_le_length_expand {h : WordHom α β} (hh : h.IsNonerasing) (w : List α) :
    w.length ≤ (h.expand w).length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [expand_cons, List.length_append, List.length_cons]
    have ha := hh a
    omega

/-- Composition `g ∘ h` of word homomorphisms `h : WordHom α β` and `g : WordHom β γ`. -/
def comp (g : WordHom β γ) (h : WordHom α β) : WordHom α γ where
  map a := g.expand (h.map a)

/-- Definitional unfolding of `WordHom.comp`. -/
theorem comp_def (g : WordHom β γ) (h : WordHom α β) :
    g.comp h = ⟨fun a ↦ g.expand (h.map a)⟩ := rfl

@[simp, grind =]
theorem comp_map (g : WordHom β γ) (h : WordHom α β) (a : α) :
    (g.comp h).map a = g.expand (h.map a) := rfl

@[simp, grind =]
theorem expand_comp (g : WordHom β γ) (h : WordHom α β) (w : List α) :
    (g.comp h).expand w = g.expand (h.expand w) := by
  induction w with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Composition of non-erasing word homomorphisms is non-erasing. -/
theorem IsNonerasing.comp {g : WordHom β γ} {h : WordHom α β}
    (hg : g.IsNonerasing) (hh : h.IsNonerasing) : (g.comp h).IsNonerasing := by
  intro a
  simpa using (hh a).trans_le (length_le_length_expand hg (h.map a))

/-- Associativity of word homomorphism composition. -/
theorem comp_assoc {δ : Type*} (f : WordHom γ δ) (g : WordHom β γ) (h : WordHom α β) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  WordHom.ext (funext fun a ↦ by simp only [comp_map, expand_comp])

/-- Promote a letter-to-letter map `f : α → β` to a word homomorphism `a ↦ [f a]`. -/
def ofFun (f : α → β) : WordHom α β where
  map a := [f a]

/-- Definitional unfolding of `WordHom.ofFun`. -/
theorem ofFun_def (f : α → β) : ofFun f = ⟨fun a ↦ [f a]⟩ := rfl

@[simp, grind =]
theorem ofFun_map (f : α → β) (a : α) : (ofFun f).map a = [f a] := rfl

@[simp, grind =]
theorem expand_ofFun (f : α → β) (w : List α) : (ofFun f).expand w = w.map f := by
  induction w with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Composition of letter-to-letter codings corresponds to function composition. -/
theorem comp_ofFun (f : β → γ) (g : α → β) :
    (ofFun f).comp (ofFun g) = ofFun (f ∘ g) :=
  WordHom.ext (funext fun a ↦ by simp only [comp_map, ofFun_map, expand_singleton,
    Function.comp_apply])

/-- Every letter-to-letter coding `ofFun f` is non-erasing. -/
theorem ofFun_isNonerasing (f : α → β) : (ofFun f).IsNonerasing := fun _ ↦ by simp

end Basic

section InfiniteAction

variable {α β γ : Type*}

/-- For a non-erasing homomorphism `h`, the expansion of `List.infPrefix w (n + 1)` has length
strictly greater than `n`. -/
theorem lt_length_expand_infPrefix {h : WordHom α β} (hh : h.IsNonerasing)
    (w : ℕ → α) (n : ℕ) :
    n < (h.expand (List.infPrefix w (n + 1))).length := by
  have hlen := length_le_length_expand hh (List.infPrefix w (n + 1))
  rw [List.length_infPrefix] at hlen
  omega

/-- Action of a non-erasing word homomorphism `h : WordHom α β` on a right-infinite word
`w : ℕ → α`, obtained from the expansion of the `(n + 1)`-prefix at index `n`. -/
def applyInf (h : WordHom α β) (hh : h.IsNonerasing) (w : ℕ → α) (n : ℕ) : β :=
  (h.expand (List.infPrefix w (n + 1)))[n]'(lt_length_expand_infPrefix hh w n)

/-- Definitional unfolding of `WordHom.applyInf`. -/
theorem applyInf_def (h : WordHom α β) (hh : h.IsNonerasing) (w : ℕ → α) (n : ℕ) :
    h.applyInf hh w n =
      (h.expand (List.infPrefix w (n + 1)))[n]'(lt_length_expand_infPrefix hh w n) := rfl

/-- Changing the proof of `h.IsNonerasing` or replacing `h` by an equal homomorphism leaves
`applyInf` unchanged. -/
theorem applyInf_congr {h₁ h₂ : WordHom α β} (heq : h₁ = h₂)
    (hh₁ : h₁.IsNonerasing) (hh₂ : h₂.IsNonerasing) (w : ℕ → α) :
    h₁.applyInf hh₁ w = h₂.applyInf hh₂ w := by
  subst heq
  rfl

/-- Prefix-length independence of `applyInf`: any prefix expansion long enough to reach index `n`
evaluates to `h.applyInf hh w n`. -/
theorem getElem_expand_infPrefix {h : WordHom α β} (hh : h.IsNonerasing) (w : ℕ → α)
    {m n : ℕ} (hn : n < (h.expand (List.infPrefix w m)).length) :
    (h.expand (List.infPrefix w m))[n] = h.applyInf hh w n := by
  rw [applyInf_def]
  rcases le_total m (n + 1) with hm | hm
  · have hp : h.expand (List.infPrefix w m) <+: h.expand (List.infPrefix w (n + 1)) :=
      h.expand_prefix_of_prefix (List.infPrefix_prefix_of_le hm)
    exact hp.getElem hn
  · have hp : h.expand (List.infPrefix w (n + 1)) <+: h.expand (List.infPrefix w m) :=
      h.expand_prefix_of_prefix (List.infPrefix_prefix_of_le hm)
    exact (hp.getElem (lt_length_expand_infPrefix hh w n)).symm

/-- The prefix of `h.applyInf hh w` of length `(h.expand (List.infPrefix w m)).length` equals
`h.expand (List.infPrefix w m)`. -/
theorem infPrefix_applyInf_length_expand (h : WordHom α β) (hh : h.IsNonerasing)
    (w : ℕ → α) (m : ℕ) :
    List.infPrefix (h.applyInf hh w) (h.expand (List.infPrefix w m)).length =
      h.expand (List.infPrefix w m) := by
  refine List.ext_getElem (List.length_infPrefix _ _) fun n hn₁ hn₂ ↦ ?_
  rw [List.getElem_infPrefix, getElem_expand_infPrefix hh w hn₂]

/-- Cumulative block boundary `blockEnd h w k` after expanding the first `k` letters of `w`. -/
def blockEnd (h : WordHom α β) (w : ℕ → α) (k : ℕ) : ℕ :=
  (h.expand (List.infPrefix w k)).length

/-- Definitional unfolding of `WordHom.blockEnd`. -/
theorem blockEnd_def (h : WordHom α β) (w : ℕ → α) (k : ℕ) :
    h.blockEnd w k = (h.expand (List.infPrefix w k)).length := rfl

@[simp, grind =]
theorem blockEnd_zero (h : WordHom α β) (w : ℕ → α) : h.blockEnd w 0 = 0 := by
  simp [blockEnd_def]

/-- Successor recurrence for block boundaries: `blockEnd h w (k + 1) = blockEnd h w k +
|(h.map (w k))|`. -/
theorem blockEnd_succ (h : WordHom α β) (w : ℕ → α) (k : ℕ) :
    h.blockEnd w (k + 1) = h.blockEnd w k + (h.map (w k)).length := by
  simp [blockEnd_def, List.infPrefix_succ]

/-- Block boundaries are monotone in the block index `k`. -/
theorem blockEnd_mono (h : WordHom α β) (w : ℕ → α) : Monotone (h.blockEnd w) := by
  intro m n hmn
  exact (h.expand_prefix_of_prefix (List.infPrefix_prefix_of_le hmn)).length_le

/-- For a non-erasing homomorphism, block boundaries are strictly increasing. -/
theorem blockEnd_strictMono {h : WordHom α β} (hh : h.IsNonerasing) (w : ℕ → α) :
    StrictMono (h.blockEnd w) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [blockEnd_succ]
  exact Nat.lt_add_of_pos_right (hh (w k))

/-- Every position `n` lies in a unique block `[blockEnd h w k, blockEnd h w (k + 1))`. -/
theorem exists_blockEnd_le_lt {h : WordHom α β} (hh : h.IsNonerasing) (w : ℕ → α) (n : ℕ) :
    ∃ k : ℕ, h.blockEnd w k ≤ n ∧ n < h.blockEnd w (k + 1) := by
  classical
  have hex : ∃ k : ℕ, n < h.blockEnd w (k + 1) := by
    refine ⟨n, ?_⟩
    have hlen := length_le_length_expand hh (List.infPrefix w (n + 1))
    rw [List.length_infPrefix] at hlen
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hlen
  let k := Nat.find hex
  refine ⟨k, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · have hnot := Nat.find_min hex (Nat.sub_lt hkpos Nat.zero_lt_one)
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
    rw [hsub] at hnot
    exact Nat.le_of_not_lt hnot

/-- Every position `n` splits uniquely as `h.blockEnd w k + j` with `j < (h.map (w k)).length`. -/
theorem exists_blockEnd_add_eq {h : WordHom α β} (hh : h.IsNonerasing) (w : ℕ → α) (n : ℕ) :
    ∃ k j : ℕ, j < (h.map (w k)).length ∧ n = h.blockEnd w k + j := by
  obtain ⟨k, hle, hlt⟩ := exists_blockEnd_le_lt hh w n
  rw [blockEnd_succ] at hlt
  exact ⟨k, n - h.blockEnd w k, by omega, by omega⟩

/-- The `k`-th contiguous block of `h.applyInf hh w` equals `h.map (w k)`. -/
theorem infSlice_applyInf_block (h : WordHom α β) (hh : h.IsNonerasing)
    (w : ℕ → α) (k : ℕ) :
    List.infSlice (h.applyInf hh w) (h.blockEnd w k) (h.map (w k)).length = h.map (w k) := by
  have h1 := infPrefix_applyInf_length_expand h hh w (k + 1)
  have h2 := infPrefix_applyInf_length_expand h hh w k
  rw [← blockEnd_def] at h2
  rw [← blockEnd_def, blockEnd_succ, List.infPrefix_add, h2] at h1
  rw [List.infPrefix_succ, expand_append, expand_singleton] at h1
  exact List.append_cancel_left h1

/-- Within the `k`-th block of `h.applyInf hh w`, indexing at offset `j < (h.map (w k)).length`
yields `(h.map (w k))[j]`. -/
theorem applyInf_blockEnd_add (h : WordHom α β) (hh : h.IsNonerasing)
    (w : ℕ → α) (k j : ℕ) (hj : j < (h.map (w k)).length) :
    h.applyInf hh w (h.blockEnd w k + j) = (h.map (w k))[j] := by
  have hj' :
      j < (List.infSlice (h.applyInf hh w) (h.blockEnd w k) (h.map (w k)).length).length := by
    rwa [List.length_infSlice]
  have hget := congrArg (fun l : List β ↦ l[j]?) (infSlice_applyInf_block h hh w k)
  simp only [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj, List.getElem_infSlice,
    Option.some.injEq] at hget
  exact hget

/-- At the `k`-th block start `h.blockEnd w k`, `h.applyInf hh w` equals the first letter
of `h.map (w k)`. -/
theorem applyInf_blockEnd (h : WordHom α β) (hh : h.IsNonerasing) (w : ℕ → α) (k : ℕ) :
    h.applyInf hh w (h.blockEnd w k) = (h.map (w k))[0]'(hh (w k)) := by
  simpa only [Nat.add_zero] using applyInf_blockEnd_add h hh w k 0 (hh (w k))

/-- Applying a letter-to-letter coding `ofFun f` to an infinite word `w` equals `f ∘ w`. -/
@[simp, grind =]
theorem applyInf_ofFun (f : α → β) (hh : (ofFun f).IsNonerasing) (w : ℕ → α) :
    (ofFun f).applyInf hh w = f ∘ w := by
  funext n
  simp only [applyInf_def, expand_ofFun, List.getElem_map,
    List.getElem_infPrefix, Function.comp_apply]

/-- Applying a composition `g.comp h` to an infinite word equals iterating `h` then `g`. -/
theorem applyInf_comp (g : WordHom β γ) (h : WordHom α β)
    (hg : g.IsNonerasing) (hh : h.IsNonerasing) (w : ℕ → α) :
    (g.comp h).applyInf (hg.comp hh) w = g.applyInf hg (h.applyInf hh w) := by
  funext n
  let u := h.expand (List.infPrefix w (n + 1))
  have hu_len : n + 1 ≤ u.length := by
    simpa only [u, List.length_infPrefix] using
      length_le_length_expand hh (List.infPrefix w (n + 1))
  have hgu_len : n < (g.expand u).length := by
    have := length_le_length_expand hg u
    omega
  have hpref : List.infPrefix (h.applyInf hh w) u.length = u :=
    infPrefix_applyInf_length_expand h hh w (n + 1)
  have h1 : n < (g.expand (List.infPrefix (h.applyInf hh w) u.length)).length := by
    rwa [hpref]
  have h2 : n < ((g.comp h).expand (List.infPrefix w (n + 1))).length := by
    simpa only [expand_comp] using hgu_len
  rw [← getElem_expand_infPrefix (hg.comp hh) w h2,
    ← getElem_expand_infPrefix hg (h.applyInf hh w) h1]
  simp only [hpref, u, expand_comp]

/-- Non-erasing word homomorphisms preserve factors of infinite words via `expand`. -/
theorem isFactorOfInf_applyInf_expand {h : WordHom α β} (hh : h.IsNonerasing)
    {w : ℕ → α} {u : List α} (hu : List.IsFactorOfInf u w) :
    List.IsFactorOfInf (h.expand u) (h.applyInf hh w) := by
  rw [List.isFactorOfInf_iff_exists_infix_infPrefix] at hu ⊢
  rcases hu with ⟨m, hm⟩
  refine ⟨(h.expand (List.infPrefix w m)).length, ?_⟩
  rw [infPrefix_applyInf_length_expand]
  exact h.expand_infix_of_infix hm

end InfiniteAction

section Prolongable

variable {α β : Type*}

/-- The `m`-th iterated finite word `φ.expand^[m] [a₀]` starting from `a₀`. -/
def iter (φ : WordHom α α) (a₀ : α) (m : ℕ) : List α := φ.expand^[m] [a₀]

/-- Definitional unfolding of `WordHom.iter`. -/
theorem iter_def (φ : WordHom α α) (a₀ : α) (m : ℕ) :
    φ.iter a₀ m = φ.expand^[m] [a₀] := rfl

@[simp, grind =]
theorem iter_zero (φ : WordHom α α) (a₀ : α) : φ.iter a₀ 0 = [a₀] := rfl

theorem iter_one (φ : WordHom α α) (a₀ : α) : φ.iter a₀ 1 = φ.map a₀ := by
  simp [iter_def]

theorem iter_succ (φ : WordHom α α) (a₀ : α) (m : ℕ) :
    φ.iter a₀ (m + 1) = φ.expand (φ.iter a₀ m) :=
  Function.iterate_succ_apply' φ.expand m [a₀]

theorem iter_succ' (φ : WordHom α α) (a₀ : α) (m : ℕ) :
    φ.iter a₀ (m + 1) = φ.expand^[m] (φ.map a₀) := by
  rw [iter_def, Function.iterate_succ_apply, expand_singleton]

/-- An endomorphism `φ : WordHom α α` is strictly prolongable at `a₀` if it is non-erasing
and `φ.map a₀ = a₀ :: u` for a nonempty word `u`. -/
def IsStrictlyProlongable (φ : WordHom α α) (a₀ : α) : Prop :=
  φ.IsNonerasing ∧ ∃ u : List α, u ≠ [] ∧ φ.map a₀ = a₀ :: u

/-- Definitional unfolding of `WordHom.IsStrictlyProlongable`. -/
theorem isStrictlyProlongable_def (φ : WordHom α α) (a₀ : α) :
    φ.IsStrictlyProlongable a₀ =
      (φ.IsNonerasing ∧ ∃ u : List α, u ≠ [] ∧ φ.map a₀ = a₀ :: u) := rfl

@[simp, grind =]
theorem isStrictlyProlongable_iff (φ : WordHom α α) (a₀ : α) :
    φ.IsStrictlyProlongable a₀ ↔
      φ.IsNonerasing ∧ ∃ u : List α, u ≠ [] ∧ φ.map a₀ = a₀ :: u := Iff.rfl

/-- Decidable-friendly characterization of `IsStrictlyProlongable` via `head?` and length. -/
theorem isStrictlyProlongable_iff_head? (φ : WordHom α α) (a₀ : α) :
    φ.IsStrictlyProlongable a₀ ↔
      φ.IsNonerasing ∧ (φ.map a₀).head? = some a₀ ∧ 2 ≤ (φ.map a₀).length := by
  constructor
  · rintro ⟨hne, u, hu, hmap⟩
    refine ⟨hne, by simp [hmap], ?_⟩
    have hlen : 0 < u.length := List.length_pos_of_ne_nil hu
    simp only [hmap, List.length_cons]
    omega
  · rintro ⟨hne, hhead, hlen⟩
    rcases hmap : φ.map a₀ with _ | ⟨x, u⟩
    · simp [hmap] at hlen
    · simp only [hmap, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hu : u ≠ [] := by
        intro hnil
        simp [hmap, hnil] at hlen
      exact ⟨hne, u, hu, hmap⟩

/-- Extracting the underlying `IsNonerasing` witness from `IsStrictlyProlongable`. -/
theorem IsStrictlyProlongable.isNonerasing {φ : WordHom α α} {a₀ : α}
    (hφ : φ.IsStrictlyProlongable a₀) : φ.IsNonerasing := hφ.1

/-- Under `IsStrictlyProlongable`, each iterate `φ.iter a₀ m` is a prefix of the next iterate. -/
theorem iter_prefix_succ {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀) (m : ℕ) :
    φ.iter a₀ m <+: φ.iter a₀ (m + 1) := by
  induction m with
  | zero =>
    rcases hφ.2 with ⟨u, _, hmap⟩
    rw [iter_zero, iter_one, hmap]
    exact ⟨u, rfl⟩
  | succ m ih =>
    rw [iter_succ, iter_succ]
    exact φ.expand_prefix_of_prefix ih

/-- Under `IsStrictlyProlongable`, `φ.iter a₀ m` is a prefix of `φ.iter a₀ n` whenever `m ≤ n`. -/
theorem iter_prefix_of_le {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀)
    {m n : ℕ} (hmn : m ≤ n) :
    φ.iter a₀ m <+: φ.iter a₀ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (iter_prefix_succ hφ n)

/-- Under `IsStrictlyProlongable`, the iterate length strictly increases at each step. -/
theorem length_iter_lt_succ {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀)
    (m : ℕ) :
    (φ.iter a₀ m).length < (φ.iter a₀ (m + 1)).length := by
  have h0m : [a₀] <+: φ.iter a₀ m := by
    simpa only [iter_zero] using iter_prefix_of_le hφ (Nat.zero_le m)
  rcases h0m with ⟨v, hv⟩
  rcases hφ.2 with ⟨u, hu, hmap⟩
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hv_le : v.length ≤ (φ.expand v).length := length_le_length_expand hφ.1 v
  rw [iter_succ, ← hv, List.singleton_append, expand_cons, hmap]
  simp only [List.length_append, List.length_cons]
  omega

/-- Under `IsStrictlyProlongable`, `(φ.iter a₀ m).length` is at least `m + 1`. -/
theorem succ_le_length_iter {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀)
    (m : ℕ) :
    m + 1 ≤ (φ.iter a₀ m).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := length_iter_lt_succ hφ m
    omega

/-- Under `IsStrictlyProlongable`, `(φ.iter a₀ n).length` is strictly greater than `n`. -/
theorem lt_length_iter {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀)
    (n : ℕ) :
    n < (φ.iter a₀ n).length :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (succ_le_length_iter hφ n)

/-- The unique right-infinite fixed point of a strictly prolongable endomorphism `φ` at `a₀`,
whose `n`-th letter is `(φ.iter a₀ n)[n]`. -/
def fixedPoint (φ : WordHom α α) {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀) (n : ℕ) : α :=
  (φ.iter a₀ n)[n]'(lt_length_iter hφ n)

/-- Definitional unfolding of `WordHom.fixedPoint`. -/
theorem fixedPoint_def (φ : WordHom α α) {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀) (n : ℕ) :
    φ.fixedPoint hφ n = (φ.iter a₀ n)[n]'(lt_length_iter hφ n) := rfl

/-- At any index `n < (φ.iter a₀ m).length`, `φ.fixedPoint hφ n` agrees with `(φ.iter a₀ m)[n]`. -/
theorem fixedPoint_eq_getElem {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀)
    {m n : ℕ} (hn : n < (φ.iter a₀ m).length) :
    φ.fixedPoint hφ n = (φ.iter a₀ m)[n] := by
  rw [fixedPoint_def]
  rcases le_total n m with hnm | hmn
  · exact (iter_prefix_of_le hφ hnm).getElem (lt_length_iter hφ n)
  · exact ((iter_prefix_of_le hφ hmn).getElem hn).symm

/-- The initial letter of `φ.fixedPoint hφ` is `a₀`. -/
@[simp, grind =]
theorem fixedPoint_zero (φ : WordHom α α) {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀) :
    φ.fixedPoint hφ 0 = a₀ := rfl

/-- The `(φ.iter a₀ m).length`-prefix of `φ.fixedPoint hφ` equals `φ.iter a₀ m`. -/
theorem infPrefix_fixedPoint_length_iter (φ : WordHom α α) {a₀ : α}
    (hφ : φ.IsStrictlyProlongable a₀) (m : ℕ) :
    List.infPrefix (φ.fixedPoint hφ) (φ.iter a₀ m).length = φ.iter a₀ m := by
  refine List.ext_getElem (List.length_infPrefix _ _) fun n _ hn₂ ↦ ?_
  rw [List.getElem_infPrefix, fixedPoint_eq_getElem hφ hn₂]

/-- `φ.fixedPoint hφ` is a fixed point of `φ.applyInf hφ.1`. -/
theorem applyInf_fixedPoint (φ : WordHom α α) {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀) :
    φ.applyInf hφ.1 (φ.fixedPoint hφ) = φ.fixedPoint hφ := by
  funext n
  have hlen : n < (φ.expand (List.infPrefix (φ.fixedPoint hφ) (φ.iter a₀ n).length)).length := by
    rw [infPrefix_fixedPoint_length_iter φ hφ n, ← iter_succ]
    exact (lt_length_iter hφ n).trans (length_iter_lt_succ hφ n)
  have heq : φ.expand (List.infPrefix (φ.fixedPoint hφ) (φ.iter a₀ n).length) =
      φ.iter a₀ (n + 1) := by
    rw [infPrefix_fixedPoint_length_iter φ hφ n, iter_succ]
  have hlen' : n < (φ.iter a₀ (n + 1)).length := heq ▸ hlen
  calc
    φ.applyInf hφ.1 (φ.fixedPoint hφ) n
        = (φ.expand (List.infPrefix (φ.fixedPoint hφ) (φ.iter a₀ n).length))[n]'hlen :=
          (getElem_expand_infPrefix hφ.1 (φ.fixedPoint hφ) hlen).symm
    _ = (φ.iter a₀ (n + 1))[n]'hlen' := by simp only [heq]
    _ = φ.fixedPoint hφ n := (fixedPoint_eq_getElem hφ hlen').symm

/-- Uniqueness of the fixed point: any `x : ℕ → α` starting at `a₀` and fixed by
`φ.applyInf hφ.1` equals `φ.fixedPoint hφ`. -/
theorem eq_fixedPoint_of_applyInf {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀)
    {x : ℕ → α} (hx0 : x 0 = a₀) (hfix : φ.applyInf hφ.1 x = x) :
    x = φ.fixedPoint hφ := by
  have hpref : ∀ m : ℕ, List.infPrefix x (φ.iter a₀ m).length = φ.iter a₀ m := by
    intro m
    induction m with
    | zero =>
      simp [iter_zero, hx0]
    | succ m ih =>
      have h1 := infPrefix_applyInf_length_expand φ hφ.1 x (φ.iter a₀ m).length
      rw [hfix, ih, ← iter_succ] at h1
      exact h1
  funext n
  have hlen := lt_length_iter hφ n
  have hlen' : n < (List.infPrefix x (φ.iter a₀ n).length).length := by rwa [hpref n]
  calc
    x n = (List.infPrefix x (φ.iter a₀ n).length)[n]'hlen' :=
          (List.getElem_infPrefix x (φ.iter a₀ n).length n hlen').symm
    _ = (φ.iter a₀ n)[n]'hlen := by simp only [hpref n]
    _ = φ.fixedPoint hφ n := (fixedPoint_eq_getElem hφ hlen).symm

/-- Characterization of the fixed point of a strictly prolongable endomorphism `φ` at `a₀`. -/
theorem eq_fixedPoint_iff_applyInf {φ : WordHom α α} {a₀ : α} (hφ : φ.IsStrictlyProlongable a₀)
    {x : ℕ → α} :
    x = φ.fixedPoint hφ ↔ x 0 = a₀ ∧ φ.applyInf hφ.1 x = x :=
  ⟨fun h ↦ h ▸ ⟨φ.fixedPoint_zero hφ, φ.applyInf_fixedPoint hφ⟩,
    fun ⟨hx0, hfix⟩ ↦ eq_fixedPoint_of_applyInf hφ hx0 hfix⟩

/-- **Intertwining theorem**: if `φ : WordHom α α` and `ψ : WordHom β β` are strictly prolongable
at `a₀` and `b₀`, `h : WordHom α β` is non-erasing, `ψ ∘ h = h ∘ φ`, and `h.map a₀` begins with
`b₀`, then `h.applyInf hh (φ.fixedPoint hφ) = ψ.fixedPoint hψ`. -/
theorem applyInf_fixedPoint_of_comm {φ : WordHom α α} {ψ : WordHom β β} (h : WordHom α β)
    {a₀ : α} {b₀ : β} (hφ : φ.IsStrictlyProlongable a₀) (hψ : ψ.IsStrictlyProlongable b₀)
    (hh : h.IsNonerasing) (hcomm : ∀ a, ψ.expand (h.map a) = h.expand (φ.map a))
    (hstart : ∃ tail, h.map a₀ = b₀ :: tail) :
    h.applyInf hh (φ.fixedPoint hφ) = ψ.fixedPoint hψ := by
  refine eq_fixedPoint_of_applyInf hψ ?_ ?_
  · rcases hstart with ⟨tail, htail⟩
    have hlen : 0 < (h.expand (List.infPrefix (φ.fixedPoint hφ) 1)).length := by
      have := length_le_length_expand hh (List.infPrefix (φ.fixedPoint hφ) 1)
      rw [List.length_infPrefix] at this
      omega
    rw [← getElem_expand_infPrefix hh (φ.fixedPoint hφ) hlen]
    have hpre : h.expand (List.infPrefix (φ.fixedPoint hφ) 1) = b₀ :: tail := by
      simp [List.infPrefix_one, htail]
    simp only [hpre, List.getElem_cons_zero]
  · have hcomp : ψ.comp h = h.comp φ := WordHom.ext (funext fun a ↦ by
      simpa only [comp_map] using hcomm a)
    calc
      ψ.applyInf hψ.1 (h.applyInf hh (φ.fixedPoint hφ))
          = (ψ.comp h).applyInf (hψ.1.comp hh) (φ.fixedPoint hφ) :=
            (applyInf_comp ψ h hψ.1 hh (φ.fixedPoint hφ)).symm
      _ = (h.comp φ).applyInf (hh.comp hφ.1) (φ.fixedPoint hφ) :=
            applyInf_congr hcomp _ _ _
      _ = h.applyInf hh (φ.applyInf hφ.1 (φ.fixedPoint hφ)) :=
            applyInf_comp h φ hh hφ.1 (φ.fixedPoint hφ)
      _ = h.applyInf hh (φ.fixedPoint hφ) := by rw [applyInf_fixedPoint]

/-- A finite word `u` is a factor of `φ.fixedPoint hφ` iff `u` is an infix of some iterate
`φ.iter a₀ m`. -/
theorem isFactorOfInf_fixedPoint_iff {φ : WordHom α α} {a₀ : α}
    (hφ : φ.IsStrictlyProlongable a₀) {u : List α} :
    List.IsFactorOfInf u (φ.fixedPoint hφ) ↔ ∃ m : ℕ, u <:+: φ.iter a₀ m := by
  rw [List.isFactorOfInf_iff_exists_infix_infPrefix]
  constructor
  · rintro ⟨n, hn⟩
    have hle : n ≤ (φ.iter a₀ n).length := (lt_length_iter hφ n).le
    have hpref : List.infPrefix (φ.fixedPoint hφ) n <+: φ.iter a₀ n := by
      simpa only [infPrefix_fixedPoint_length_iter] using
        List.infPrefix_prefix_of_le (w := φ.fixedPoint hφ) hle
    exact ⟨n, hn.trans hpref.isInfix⟩
  · rintro ⟨m, hm⟩
    exact ⟨(φ.iter a₀ m).length, by rwa [infPrefix_fixedPoint_length_iter]⟩

end Prolongable

section UniformBridge

/-- View a `TauCeti.UniformMorphism k α` as a `WordHom α α` sending `a ↦ φ.wordBlock a`. -/
def ofUniform {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α) : WordHom α α where
  map := φ.wordBlock

/-- Definitional unfolding of `WordHom.ofUniform`. -/
theorem ofUniform_def {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α) :
    ofUniform φ = ⟨φ.wordBlock⟩ := rfl

@[simp, grind =]
theorem ofUniform_map {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α) (a : α) :
    (ofUniform φ).map a = φ.wordBlock a := rfl

@[simp, grind =]
theorem expand_ofUniform {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α) (w : List α) :
    (ofUniform φ).expand w = φ.expandWord w := by
  induction w with
  | nil => simp [TauCeti.UniformMorphism.expandWord_nil]
  | cons a u ih => simp [TauCeti.UniformMorphism.expandWord_cons, ih]

@[simp, grind =]
theorem iter_ofUniform {k : ℕ} {α : Type*} (φ : TauCeti.UniformMorphism k α) (a₀ : α) (m : ℕ) :
    (ofUniform φ).iter a₀ m = φ.iterWord a₀ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iter_succ, TauCeti.UniformMorphism.iterWord_succ, expand_ofUniform, ih]

/-- For `NeZero k`, `ofUniform φ` is non-erasing. -/
theorem ofUniform_isNonerasing {k : ℕ} [NeZero k] {α : Type*}
    (φ : TauCeti.UniformMorphism k α) : (ofUniform φ).IsNonerasing := by
  intro a
  rw [ofUniform_map, φ.length_wordBlock]
  exact NeZero.pos k

/-- For `2 ≤ k`, a prolongable `TauCeti.UniformMorphism` induces a strictly prolongable
`WordHom`. -/
theorem ofUniform_isStrictlyProlongable {k : ℕ} [NeZero k] {α : Type*}
    {φ : TauCeti.UniformMorphism k α} {a₀ : α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    (ofUniform φ).IsStrictlyProlongable a₀ := by
  refine ⟨ofUniform_isNonerasing φ, ?_⟩
  have hlen : (φ.wordBlock a₀).length = k := φ.length_wordBlock a₀
  rcases hwb : φ.wordBlock a₀ with _ | ⟨x, u⟩
  · simp [hwb] at hlen
    omega
  · have hx : x = (φ.wordBlock a₀)[0]'(by rw [hlen]; omega) := by simp [hwb]
    have hx' : (φ.wordBlock a₀)[0]'(by rw [hlen]; omega) = a₀ := by
      rw [φ.getElem_wordBlock a₀ 0 (by rw [hlen]; omega)]
      exact hφ.block_zero
    have hu : u ≠ [] := by
      intro hnil
      simp [hwb, hnil] at hlen
      omega
    exact ⟨u, hu, by rw [ofUniform_map, hwb, hx, hx']⟩

/-- The `WordHom.fixedPoint` of `ofUniform φ` agrees with `TauCeti.UniformMorphism.fixedPoint`. -/
theorem fixedPoint_ofUniform_eq {k : ℕ} [NeZero k] {α : Type*}
    (φ : TauCeti.UniformMorphism k α) (a₀ : α) (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    (ofUniform φ).fixedPoint (ofUniform_isStrictlyProlongable hk hφ) = φ.fixedPoint a₀ := by
  funext n
  have hlen : n < ((ofUniform φ).iter a₀ n).length := by
    rw [iter_ofUniform, φ.length_iterWord]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hk n)
  rw [fixedPoint_eq_getElem (ofUniform_isStrictlyProlongable hk hφ) hlen]
  have hlen' : n < (φ.iterWord a₀ n).length := by rwa [← iter_ofUniform]
  simp only [iter_ofUniform, hφ.getElem_iterWord hk n hlen']

end UniformBridge

section Primitivity

variable {α : Type*}

/-- An endomorphism `φ : WordHom α α` on a finite alphabet `α` is primitive if some positive
iterate `φ.iter a m` contains every letter `b : α` for every starting letter `a : α`. -/
def IsPrimitiveMorphism [Fintype α] (φ : WordHom α α) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ a ∈ (Finset.univ : Finset α), ∀ b ∈ (Finset.univ : Finset α),
    b ∈ φ.iter a m

/-- Definitional unfolding of `WordHom.IsPrimitiveMorphism`. -/
theorem isPrimitiveMorphism_def [Fintype α] (φ : WordHom α α) :
    φ.IsPrimitiveMorphism =
      (∃ m : ℕ, 0 < m ∧ ∀ a ∈ (Finset.univ : Finset α), ∀ b ∈ (Finset.univ : Finset α),
        b ∈ φ.iter a m) := rfl

@[simp, grind =]
theorem isPrimitiveMorphism_iff [Fintype α] (φ : WordHom α α) :
    φ.IsPrimitiveMorphism ↔ ∃ m : ℕ, 0 < m ∧ ∀ a b : α, b ∈ φ.iter a m := by
  simp only [isPrimitiveMorphism_def, Finset.mem_univ, forall_true_left]

/-- Direct verification helper for `IsPrimitiveMorphism` at an explicit positive power `m`. -/
theorem isPrimitiveMorphism_of_iter [Fintype α] {φ : WordHom α α} {m : ℕ}
    (hm : 0 < m) (h : ∀ a b : α, b ∈ φ.iter a m) : φ.IsPrimitiveMorphism :=
  ⟨m, hm, fun a _ b _ ↦ h a b⟩

/-- Deduplicated one-step letter-reachability list for verifying primitivity over finite
alphabets without exponential word-length blowup. -/
def stepLetters [DecidableEq α] (φ : WordHom α α) (l : List α) : List α :=
  (l.flatMap φ.map).dedup

/-- Definitional unfolding of `WordHom.stepLetters`. -/
theorem stepLetters_def [DecidableEq α] (φ : WordHom α α) (l : List α) :
    φ.stepLetters l = (l.flatMap φ.map).dedup := rfl

@[simp, grind =]
theorem mem_stepLetters [DecidableEq α] (φ : WordHom α α) (l : List α) (b : α) :
    b ∈ φ.stepLetters l ↔ ∃ c ∈ l, b ∈ φ.map c := by
  simp only [stepLetters_def, List.mem_dedup, List.mem_flatMap]

/-- Letter membership in `(φ.stepLetters)^[m] [a]` coincides with letter membership in
`φ.iter a m`. -/
theorem mem_iterate_stepLetters_iff [DecidableEq α] (φ : WordHom α α) (a b : α) (m : ℕ) :
    b ∈ φ.stepLetters^[m] [a] ↔ b ∈ φ.iter a m := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', iter_succ, mem_stepLetters, expand_def, List.mem_flatMap]
    exact ⟨fun ⟨c, hc, hbc⟩ ↦ ⟨c, (ih c).mp hc, hbc⟩,
      fun ⟨c, hc, hbc⟩ ↦ ⟨c, (ih c).mpr hc, hbc⟩⟩

/-- Fast deduplicated verification helper for `IsPrimitiveMorphism` at power `m`. -/
theorem isPrimitiveMorphism_of_stepLetters [Fintype α] [DecidableEq α] {φ : WordHom α α}
    {m : ℕ} (hm : 0 < m) (h : ∀ a b : α, b ∈ φ.stepLetters^[m] [a]) :
    φ.IsPrimitiveMorphism :=
  isPrimitiveMorphism_of_iter hm fun a b ↦ (mem_iterate_stepLetters_iff φ a b m).mp (h a b)

/-- Transitivity of letter reachability across iterate exponents. -/
theorem mem_iter_add_of_mem {φ : WordHom α α} {a b c : α} {m n : ℕ}
    (hb : b ∈ φ.iter a m) (hc : c ∈ φ.iter b n) :
    c ∈ φ.iter a (m + n) := by
  have heq : φ.iter a (m + n) = φ.expand^[n] (φ.iter a m) := by
    rw [iter_def, iter_def, add_comm, Function.iterate_add_apply]
  rw [heq]
  rcases List.append_of_mem hb with ⟨u, v, huv⟩
  rw [huv, expand_iterate_append]
  have hcons : φ.expand^[n] (b :: v) = φ.iter b n ++ φ.expand^[n] v := by
    change φ.expand^[n] ([b] ++ v) = φ.iter b n ++ φ.expand^[n] v
    rw [expand_iterate_append, iter_def]
  rw [hcons]
  simp only [List.mem_append]
  exact Or.inr (Or.inl hc)

end Primitivity

section Witnesses

/-- The Fibonacci endomorphism `0 ↦ [0, 1]`, `1 ↦ [0]` on `Fin 2`. -/
def fibWordHom : WordHom (Fin 2) (Fin 2) where
  map a := if a = 0 then [0, 1] else [0]

/-- Image of `0` under `fibWordHom` is `[0, 1]`. -/
@[simp, grind =]
theorem fibWordHom_map_zero : fibWordHom.map 0 = [0, 1] := rfl

/-- Image of `1` under `fibWordHom` is `[0]`. -/
@[simp, grind =]
theorem fibWordHom_map_one : fibWordHom.map 1 = [0] := rfl

/-- Non-vacuity witness: `fibWordHom` is strictly prolongable at `0`. -/
theorem fibWordHom_isStrictlyProlongable : fibWordHom.IsStrictlyProlongable 0 :=
  ⟨by rw [isNonerasing_iff]; decide, [1], by decide, rfl⟩

/-- Non-vacuity witness: `fibWordHom` is primitive with exponent `m = 2`. -/
theorem fibWordHom_isPrimitiveMorphism : fibWordHom.IsPrimitiveMorphism :=
  isPrimitiveMorphism_of_iter (m := 2) (by decide) (by decide)

/-- Initial prefix of the Fibonacci fixed point: `List.infPrefix (fibWordHom.fixedPoint ...) 5 =
[0, 1, 0, 0, 1]`. -/
theorem infPrefix_fibWordHom_fixedPoint_five :
    List.infPrefix (fibWordHom.fixedPoint fibWordHom_isStrictlyProlongable) 5 =
      [0, 1, 0, 0, 1] := by
  have hiter : fibWordHom.iter 0 3 = [0, 1, 0, 0, 1] := by decide
  have h5 : List.infPrefix (fibWordHom.fixedPoint fibWordHom_isStrictlyProlongable) 5 =
      (List.infPrefix (fibWordHom.fixedPoint fibWordHom_isStrictlyProlongable)
        (fibWordHom.iter 0 3).length).take 5 := by
    rw [List.infPrefix_take, Nat.min_eq_left (by rw [hiter]; decide)]
  rw [h5, infPrefix_fixedPoint_length_iter, hiter]
  decide

/-- Non-vacuity witness for `ofUniform`: the `2`-uniform Thue–Morse morphism `0 ↦ [0, 1]`,
`1 ↦ [1, 0]` on `Fin 2` is strictly prolongable at `0`, primitive at `m = 1`, and its `WordHom`
fixed point coincides with `TauCeti.UniformMorphism.fixedPoint`. -/
theorem thueMorse_ofUniform_witness :
    let φ : TauCeti.UniformMorphism 2 (Fin 2) := ⟨fun a d ↦ if a = d then 0 else 1⟩
    (ofUniform φ).IsStrictlyProlongable 0 ∧
      (ofUniform φ).IsPrimitiveMorphism ∧
      (ofUniform φ).fixedPoint
        (ofUniform_isStrictlyProlongable (by decide)
          ((TauCeti.UniformMorphism.isProlongable_iff φ 0).mpr (by decide))) =
        φ.fixedPoint 0 := by
  let φ : TauCeti.UniformMorphism 2 (Fin 2) := ⟨fun a d ↦ if a = d then 0 else 1⟩
  have hprol : φ.IsProlongable 0 := (TauCeti.UniformMorphism.isProlongable_iff φ 0).mpr (by decide)
  refine ⟨ofUniform_isStrictlyProlongable (by decide) hprol,
    isPrimitiveMorphism_of_iter (m := 1) (by decide) fun a b ↦ ?_,
    fixedPoint_ofUniform_eq φ 0 (by decide) hprol⟩
  rw [iter_one, ofUniform_map, φ.wordBlock_def]
  revert a b
  decide

/-- Non-vacuity witness for intertwining (`applyInf_fixedPoint_of_comm`): the complement coding
`a ↦ 1 - a` intertwines `fibWordHom` (at `0`) with the swapped Fibonacci morphism `0 ↦ [1]`,
`1 ↦ [1, 0]` (at `1`). -/
theorem fibWordHom_intertwine_witness :
    (fun a : Fin 2 ↦ 1 - a) ∘ fibWordHom.fixedPoint fibWordHom_isStrictlyProlongable =
      (⟨fun a ↦ if a = 0 then [1] else [1, 0]⟩ : WordHom (Fin 2) (Fin 2)).fixedPoint
        (a₀ := 1) ⟨by rw [isNonerasing_iff]; decide, [0], by decide, rfl⟩ := by
  let ψ : WordHom (Fin 2) (Fin 2) := ⟨fun a ↦ if a = 0 then [1] else [1, 0]⟩
  have hψ : ψ.IsStrictlyProlongable 1 := ⟨by rw [isNonerasing_iff]; decide, [0], by decide, rfl⟩
  let h : WordHom (Fin 2) (Fin 2) := ofFun fun a ↦ 1 - a
  have hcomm : ∀ a : Fin 2, ψ.expand (h.map a) = h.expand (fibWordHom.map a) := by decide
  have hinter := applyInf_fixedPoint_of_comm h fibWordHom_isStrictlyProlongable hψ
    (ofFun_isNonerasing _) hcomm ⟨[], rfl⟩
  rw [applyInf_ofFun] at hinter
  exact hinter

/-- Non-tautology witness: the constant morphism `a ↦ [0]` on `Fin 2` is non-erasing
but not primitive. -/
theorem not_isPrimitiveMorphism_constZero :
    ¬ (⟨fun _ : Fin 2 ↦ ([0] : List (Fin 2))⟩ : WordHom (Fin 2) (Fin 2)).IsPrimitiveMorphism := by
  rw [isPrimitiveMorphism_iff]
  rintro ⟨m, hm, h⟩
  have hmem := h 0 1
  have hiter : ∀ k : ℕ,
      (⟨fun _ : Fin 2 ↦ ([0] : List (Fin 2))⟩ : WordHom (Fin 2) (Fin 2)).iter 0 k = [0] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [iter_succ, ih]
  rw [hiter m] at hmem
  simp at hmem

/-- Non-tautology witness: the morphism `0 ↦ [0]`, `1 ↦ [0, 1]` on `Fin 2` is non-erasing
but not strictly prolongable at `0`. -/
theorem not_isStrictlyProlongable_zeroSingleton :
    ¬ (⟨fun a : Fin 2 ↦ if a = 0 then [0] else [0, 1]⟩ :
        WordHom (Fin 2) (Fin 2)).IsStrictlyProlongable 0 := by
  rintro ⟨_, u, hu, hmap⟩
  change ([0] : List (Fin 2)) = 0 :: u at hmap
  injection hmap with _ hnil
  exact hu hnil.symm

end Witnesses

end WordHom

end Papers.arxiv_2609_20366
