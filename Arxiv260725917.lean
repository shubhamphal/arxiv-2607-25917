module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace Arxiv260725917

/-!
# Completely Independent Spanning Trees in Dual-Cubes

We prove Section 5, Conjecture 1 of Mohammed Lalou, Nader Mbarek, Abdallah Skender, and Olivier
Togni (`arXiv:2607.25917v2`): for every `n ≥ 1` and `k ≥ 2`, if the `n`-dimensional hypercube
`Q_n` admits `k` completely independent spanning trees (CISTs), then the `(n + 1)`-dimensional
dual-cube `F_{n + 1}` also admits `k` completely independent spanning trees. The implication
extends immediately to all `n ≥ 1` and `k ≥ 1`.

We also establish:
* Hasunuma's internal-vertex characterization of CISTs for arbitrary simple graphs;
* an affine-span dichotomy for internal-vertex cores of spanning trees of `Q_n` (`n ≥ 2`), showing
  that every non-affine-spanning core is a full coordinate hyperplane and that no core in any
  `k`-CIST family (`k ≥ 2`) lies in a proper affine subspace of `𝔽₂ⁿ`;
* a sharp `2 * n + 1` spanning-tree diameter theorem for bipartite Cayley graphs of affine-spanning
  subsets of `𝔽₂ⁿ` together with a matching lower bound ruling out diameter `2 * n` for every
  spanning tree of the standard affine-basis bipartite Cayley graph (`n ≥ 1`);
* the XOR-translation cluster lift `Q_n → F_{n + 1}` preserving exact internal-core density
  (`|I(T'_i)| = 2^(n + 1) * |I(T_i)|`, zero new internal vertices) and transferring tree diameters
  via `diam(T'_i) ≤ (2 * n + 2) * diam(T_i) + (2 * n + 1)`;
* an all-`k` alternating four-copy recursive lift `F_m → F_{m + t}` (`m ≥ 2`, `k ≥ 2`, `t ≥ 1`)
  achieving asymptotic diameter increment `+6` per dimension (`diam ≤ 2 * D + 6 * t - 1`);
* a general finite abelian Cayley-cluster dual-lift theorem and its specialization to `t`-fold
  iterated dual-cubes `D^t(Q_n)` for all `t ≥ 0`;
* a self-contained Hamming-syndrome construction of `2 ^ r` CISTs in `Q_n` for every `r ≥ 1` and
  `n ≥ 4 * 2 ^ r - 3`, yielding `2 ^ r` CISTs in `F_m` for every `m ≥ 4 * 2 ^ r - 2` and explicit
  linear growth of the maximum number of CISTs in `F_m`;
* sharp regular edge-counting bounds (`k ≤ m / 2` on `F_m` for `m ≥ 2`), the balanced `2 * r`-
  regular bipartite degree-sum obstruction (`2 ≤ M % r → ¬ HasCISTs G r`) and its infinite even-
  dimensional hypercube and dual-cube obstruction families (including `Q_6` and
  `F_{10}, F_{12}, F_{14}, F_{18}, F_{20}, F_{22}, ...`), an explicit staircase construction of two
  CISTs in `Q_4` (hence in `Q_n` for `n ≥ 4` and `F_m` for `m ≥ 5`), and exact classifications of
  the maximum CIST multiplicity on `Q_1, ..., Q_6`, `F_1, F_2, F_3`, and `F_5`.
-/

/-- A spanning tree of a simple graph `G` is a subgraph `T ≤ G` that is a tree on the full vertex
set. -/
def IsSpanningTree {V : Type*} (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree

/-- A family `T : Fin k → SimpleGraph V` consists of `k` completely independent spanning trees
(CISTs) of `G` if each `T i` is a spanning tree of `G` and, for every pair of distinct indices
`i ≠ j` and distinct vertices `x ≠ y`, any path from `x` to `y` in `T i` and any path from `x` to
`y` in `T j` are edge-disjoint and share no vertex other than `x` and `y`. -/
def IsCISTFamily {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (T : Fin k → SimpleGraph V) : Prop :=
  (∀ i : Fin k, IsSpanningTree G (T i)) ∧
  ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ ⦃x y : V⦄, x ≠ y →
    ∀ (p : (T i).Walk x y) (q : (T j).Walk x y), p.IsPath → q.IsPath →
      (∀ e : Sym2 V, e ∈ p.edges → e ∉ q.edges) ∧
      (∀ v : V, v ∈ p.support → v ∈ q.support → v = x ∨ v = y)

/-- A simple graph `G` admits `k` completely independent spanning trees. -/
def HasCISTs {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Fin k → SimpleGraph V, IsCISTFamily G T

/-- A vertex `v` is an internal vertex of `T` if it has at least two distinct neighbors in `T`. -/
def IsInternalVertex {V : Type*} (T : SimpleGraph V) (v : V) : Prop :=
  ∃ a b : V, a ≠ b ∧ T.Adj v a ∧ T.Adj v b

/-- A simple graph `G` has diameter at most `D` if every pair of vertices is connected by a walk of
length at most `D`. -/
def HasDiameterAtMost {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ x y : V, ∃ p : G.Walk x y, p.length ≤ D

/-- The `n`-dimensional hypercube `Q_n` on `n`-bit binary strings `Fin n → Bool`, where two
vertices are adjacent if and only if they differ in a unique bit position. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := ∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j
  symm := ⟨fun _ _ ⟨i, hi, hj⟩ => ⟨i, hi.symm, fun j hji => (hj j hji).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hi, _⟩ => hi rfl⟩

/-- The `m`-dimensional dual-cube `F_m` on `(2 * m - 1)`-bit binary strings
`Fin (2 * m - 1) → Bool`, with bit position `2 * m - 2` serving as the class bit (`false` for
class `0`, `true` for class `1`). Two vertices differing in a unique bit position `p` are adjacent
if and only if either `0 ≤ p ≤ m - 2` and both lie in class `0`, or `m - 1 ≤ p ≤ 2 * m - 3` and
both lie in class `1`, or `p = 2 * m - 2` (cross-edge joining opposite classes). -/
def dualCube (m : ℕ) : SimpleGraph (Fin (2 * m - 1) → Bool) where
  Adj u v := ∃ p : Fin (2 * m - 1),
    u p ≠ v p ∧ (∀ q : Fin (2 * m - 1), q ≠ p → u q = v q) ∧
    ((p.1 + 1 < m ∧
        ∀ c : Fin (2 * m - 1), c.1 + 1 = 2 * m - 1 → u c = false ∧ v c = false) ∨
     (m ≤ p.1 + 1 ∧ p.1 + 1 < 2 * m - 1 ∧
        ∀ c : Fin (2 * m - 1), c.1 + 1 = 2 * m - 1 → u c = true ∧ v c = true) ∨
     p.1 + 1 = 2 * m - 1)
  symm := ⟨fun _ _ ⟨p, hp, hq, hc⟩ =>
    ⟨p, hp.symm, fun q hqp => (hq q hqp).symm,
      hc.imp (fun ⟨h1, h0⟩ => ⟨h1, fun c hc0 => (h0 c hc0).symm⟩)
        (fun h => h.imp
          (fun ⟨h1, h2, h0⟩ => ⟨h1, h2, fun c hc0 => (h0 c hc0).symm⟩) id)⟩⟩
  loopless := ⟨fun _ ⟨_, hp, _, _⟩ => hp rfl⟩

/-- Coordinatewise addition (bitwise XOR) on `n`-bit binary vectors `Fin n → Bool`. -/
def bitXor {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

/-- The `i`-th standard basis vector in `Fin n → Bool`, with `true` at `i` and `false` elsewhere. -/
def bitSingle {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then true else false

/-- The difference set `D(I) = {u ⊕ v : u, v ∈ I}` of a subset `I ⊆ (Fin n → Bool)`. -/
def xorDiffSet {n : ℕ} (I : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {d | ∃ u ∈ I, ∃ v ∈ I, d = bitXor u v}

/-- Inductive subgroup (`𝔽₂`-linear span) generated by a subset `S ⊆ (Fin n → Bool)` under
`bitXor`. -/
inductive XorSpan {n : ℕ} (S : Set (Fin n → Bool)) : (Fin n → Bool) → Prop
  | zero : XorSpan S (fun _ => false)
  | of_mem {x : Fin n → Bool} : x ∈ S → XorSpan S x
  | add {x y : Fin n → Bool} : XorSpan S x → XorSpan S y → XorSpan S (bitXor x y)

/-- The bipartite Cayley graph on `Bool × (Fin n → Bool)` associated with a subset
`I ⊆ (Fin n → Bool)`, connecting `(false, a)` and `(true, b)` if and only if `a ⊕ b ∈ I`. -/
def bipCayleyGraph (n : ℕ) (I : Set (Fin n → Bool)) :
    SimpleGraph (Bool × (Fin n → Bool)) where
  Adj p q := p.1 ≠ q.1 ∧ bitXor p.2 q.2 ∈ I
  symm := ⟨fun p q ⟨hc, hm⟩ =>
    ⟨hc.symm,
      (funext (fun i => Bool.xor_comm (q.2 i) (p.2 i)) : bitXor q.2 p.2 = bitXor p.2 q.2) ▸ hm⟩⟩
  loopless := ⟨fun _ ⟨hc, _⟩ => hc rfl⟩

/-- The standard affine-basis subset `{0} ∪ {e_i : i ∈ Fin n}` of `Fin n → Bool`. -/
def standardAffineBasis (n : ℕ) : Set (Fin n → Bool) :=
  {x | x = (fun _ => false) ∨ ∃ i : Fin n, x = bitSingle i}

/-- The Cayley-cluster dual graph over an additive commutative group `A` attached to a cluster
graph `G` on `A`: class-`false` fibers `{false} × {a} × A` and class-`true` fibers
`{true} × A × {b}` carry copies of `G`, and each `(false, a, b)` is joined by a cross-edge to
`(true, a, b)`. -/
def cayleyClusterDual (A : Type*) (G : SimpleGraph A) :
    SimpleGraph (Bool × A × A) where
  Adj p q :=
    (p.1 = false ∧ q.1 = false ∧ p.2.1 = q.2.1 ∧ G.Adj p.2.2 q.2.2) ∨
    (p.1 = true ∧ q.1 = true ∧ p.2.2 = q.2.2 ∧ G.Adj p.2.1 q.2.1) ∨
    (p.1 ≠ q.1 ∧ p.2 = q.2)
  symm := ⟨fun _ _ h =>
    h.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩)
      (fun h' => h'.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩)
        (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩))⟩
  loopless := ⟨fun _ h =>
    h.elim (fun ⟨_, _, _, h4⟩ => G.ne_of_adj h4 rfl)
      (fun h' => h'.elim (fun ⟨_, _, _, h4⟩ => G.ne_of_adj h4 rfl) (fun ⟨h1, _⟩ => h1 rfl))⟩

/-- A simple graph `G` on an additive group `A` is right-translation-invariant if `x ↦ x + a`
preserves adjacency for every `a : A`. -/
def IsTranslationInvariant {A : Type*} [Add A] (G : SimpleGraph A) : Prop :=
  ∀ (a x y : A), G.Adj (x + a) (y + a) ↔ G.Adj x y

/-- Vertex type of the `t`-fold iterated dual-cube `D^t(Q_n)`: `D^0(Q_n) = Q_n`, and
`D^{t + 1}(Q_n)` is the Cayley-cluster dual of `D^t(Q_n)`. -/
def IterDualVert (n : ℕ) : ℕ → Type
  | 0 => Fin n → Bool
  | t + 1 => Bool × IterDualVert n t × IterDualVert n t

/-- The `t`-fold iterated dual-cube graph `D^t(Q_n)`, with `D^0(Q_n) = Q_n` and `D^1(Q_n)`
isomorphic to `F_{n + 1}`. -/
def iteratedDualCube (n : ℕ) : ∀ t : ℕ, SimpleGraph (IterDualVert n t)
  | 0 => hypercube n
  | t + 1 => cayleyClusterDual (IterDualVert n t) (iteratedDualCube n t)

/-! ## Section 1: Hasunuma's internal-vertex characterization of CISTs -/

private lemma adj_of_mem_walk_edges {V : Type*} {G : SimpleGraph V} {x y a b : V}
    {p : G.Walk x y} (h : s(a, b) ∈ p.edges) : G.Adj a b := by
  induction p with
  | nil => cases h
  | @cons u w z huw rest ih =>
    rcases List.mem_cons.1 h with heq | htl
    · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huw
      · exact huw.symm
    · exact ih htl

private lemma isCycle_of_support_nodup {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hlen : 3 ≤ p.length) (hnd : p.support.tail.Nodup) : p.IsCycle := by
  have hedg : p.edges.Nodup := by
    cases p with
    | nil => exact List.nodup_nil
    | @cons _ u _ hvu r =>
      have hrp : r.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa using hnd)
      refine List.nodup_cons.2 ⟨fun hm => ?_, hrp.edges_nodup⟩
      cases r with
      | nil => cases hm
      | @cons _ w _ huw r2 =>
        rcases List.mem_cons.1 hm with he | htl
        · rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact G.ne_of_adj hvu h1
          · cases r2 with
            | nil => simp [SimpleGraph.Walk.length_cons] at hlen
            | cons _ r3 =>
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
              have hvw : v = w := h1
              exact hnd.2.1 (hvw ▸ r3.end_mem_support)
        · have hu_mem : u ∈ r2.support := r2.fst_mem_support_of_mem_edges
            (by change s(v, u) ∈ r2.edges at htl; rwa [Sym2.eq_swap] at htl)
          exact ((SimpleGraph.Walk.cons_isPath_iff huw r2).1 hrp).2 hu_mem
  exact { edges_nodup := hedg
          ne_nil := fun h => by simp [h] at hlen
          support_nodup := hnd }

private lemma not_closed_trail_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hA : G.IsAcyclic) {v : V} (w : G.Walk v v) (hnd : w.edges.Nodup) (hne : ¬ w.Nil) :
    False := by
  classical
  cases w with
  | nil => exact hne SimpleGraph.Walk.Nil.nil
  | @cons _ u _ hvu r =>
    have hnot : s(v, u) ∉ r.bypass.edges := fun hm =>
      (List.nodup_cons.1 hnd).1 (r.edges_bypass_subset_edges hm)
    have hcyc : (SimpleGraph.Walk.cons hvu r.bypass).IsCycle :=
      { edges_nodup := List.nodup_cons.2 ⟨hnot, r.bypass_isPath.edges_nodup⟩
        ne_nil := by simp
        support_nodup := by
          simpa [SimpleGraph.Walk.support_cons] using r.bypass_isPath.support_nodup }
    exact hA _ hcyc

private lemma mem_support_of_mem_rotate {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v w z : V}
    (p : G.Walk v v) (hw : w ∈ p.support) (hz : z ∈ (p.rotate w hw).support) :
    z ∈ p.support := by
  have h1 : z ∈ (p.dropUntil w hw).support ∨ z ∈ (p.takeUntil w hw).support :=
    (SimpleGraph.Walk.mem_support_append_iff (p.dropUntil w hw) (p.takeUntil w hw)).1 hz
  rw [← p.take_spec hw]
  exact (SimpleGraph.Walk.mem_support_append_iff (p.takeUntil w hw) (p.dropUntil w hw)).2 h1.symm

private lemma isInternalVertex_of_mem_path_interior {V : Type*} {G : SimpleGraph V}
    {x y v : V} {p : G.Walk x y} (hp : p.IsPath) (hv : v ∈ p.support)
    (hvx : v ≠ x) (hvy : v ≠ y) : IsInternalVertex G v := by
  induction p with
  | nil =>
    rcases List.mem_singleton.1 hv with rfl
    exact (hvx rfl).elim
  | @cons u w z huw rest ih =>
    have hnd : (u :: rest.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
    have hu_not : u ∉ rest.support := (List.nodup_cons.1 hnd).1
    have hv_rest : v ∈ rest.support := by
      rcases List.mem_cons.1 (by simpa [SimpleGraph.Walk.support_cons] using hv) with rfl | h
      · exact (hvx rfl).elim
      · exact h
    by_cases hvw : v = w
    · subst hvw
      cases rest with
      | nil => exact (hvy rfl).elim
      | @cons v t z hvt tail =>
        have hut : u ≠ t := fun h =>
          hu_not (by subst h; exact List.mem_cons_of_mem v tail.start_mem_support)
        exact ⟨u, t, hut, huw.symm, hvt⟩
    · exact ih hp.of_cons hv_rest hvw hvy

private lemma tree_path_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (p q : T.Walk x y) (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  by
    have := hT.isAcyclic.subsingleton_path x y
    exact congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : T.Path x y) ⟨q, hq⟩)

private lemma tree_first_step_mem_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v x : V} (hvx : x ≠ v) :
    ∃ (u : V) (hvu : T.Adj v u), ∀ (p : T.Walk v x), p.IsPath →
      ∃ r : T.Walk u x, p = SimpleGraph.Walk.cons hvu r ∧ v ∉ r.support := by
  rcases (hT.connected.preconnected v x).exists_isPath with ⟨p₀, hp₀⟩
  cases p₀ with
  | nil => exact (hvx rfl).elim
  | @cons v u x hvu r₀ =>
    refine ⟨u, hvu, fun p hp => ?_⟩
    have heq : p = SimpleGraph.Walk.cons hvu r₀ := tree_path_unique hT p _ hp hp₀
    have hnd : (v :: r₀.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hp₀.support_nodup
    exact ⟨r₀, heq, (List.nodup_cons.1 hnd).1⟩

private lemma tree_branch_walk_passes_through {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v u₁ u₂ x y : V} (hu₁ : T.Adj v u₁) (hu₂ : T.Adj v u₂) (hu : u₁ ≠ u₂)
    (r₁ : T.Walk u₁ x) (hr₁ : r₁.IsPath) (hv₁ : v ∉ r₁.support)
    (r₂ : T.Walk u₂ y) (hr₂ : r₂.IsPath) (hv₂ : v ∉ r₂.support) :
    x ≠ y ∧ ∃ p : T.Walk x y, p.IsPath ∧ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by
  have hvx : v ≠ x := fun h => hv₁ (h ▸ r₁.end_mem_support)
  have hvy : v ≠ y := fun h => hv₂ (h ▸ r₂.end_mem_support)
  classical
  have hdisj : ∀ z : V, z ∈ r₁.support → z ∈ r₂.support → False := by
    intro z hz₁ hz₂
    let p₁ : T.Walk v z := SimpleGraph.Walk.cons hu₁ (r₁.takeUntil z hz₁)
    let p₂ : T.Walk v z := SimpleGraph.Walk.cons hu₂ (r₂.takeUntil z hz₂)
    have hp₁ : p₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff hu₁ _).2
      ⟨hr₁.takeUntil hz₁, fun h => hv₁ (r₁.support_takeUntil_subset_support hz₁ h)⟩
    have hp₂ : p₂.IsPath := (SimpleGraph.Walk.cons_isPath_iff hu₂ _).2
      ⟨hr₂.takeUntil hz₂, fun h => hv₂ (r₂.support_takeUntil_subset_support hz₂ h)⟩
    have heq : p₁ = p₂ := tree_path_unique hT p₁ p₂ hp₁ hp₂
    have hsup := congrArg SimpleGraph.Walk.support heq
    have h1 : (r₁.takeUntil z hz₁).support.head? = some u₁ := by
      cases r₁.takeUntil z hz₁ <;> simp
    have h2 : (r₂.takeUntil z hz₂).support.head? = some u₂ := by
      cases r₂.takeUntil z hz₂ <;> simp
    have htail : (r₁.takeUntil z hz₁).support = (r₂.takeUntil z hz₂).support :=
      by simpa [p₁, p₂, SimpleGraph.Walk.support_cons] using hsup
    rw [htail, h2] at h1
    exact hu (Option.some.inj h1).symm
  have hxy : x ≠ y := fun h => hdisj x r₁.end_mem_support (h ▸ r₂.end_mem_support)
  let q : T.Walk v y := SimpleGraph.Walk.cons hu₂ r₂
  have hq : q.IsPath := (SimpleGraph.Walk.cons_isPath_iff hu₂ r₂).2 ⟨hr₂, hv₂⟩
  let p : T.Walk x y := r₁.reverse.append (SimpleGraph.Walk.cons hu₁.symm q)
  have hp_sup : p.support = r₁.support.reverse ++ (v :: r₂.support) := by
    have h1 : (SimpleGraph.Walk.cons hu₁.symm q).support = u₁ :: v :: r₂.support := rfl
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse, h1, List.tail_cons]
  have hp_nd : p.support.Nodup := by
    rw [hp_sup, List.nodup_append]
    refine ⟨List.nodup_reverse.2 hr₁.support_nodup, (List.nodup_cons.2 ⟨hv₂, hr₂.support_nodup⟩),
      fun a ha b hb hab => ?_⟩
    subst hab
    have ha' : a ∈ r₁.support := List.mem_reverse.1 ha
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact hv₁ ha'
    · exact hdisj a ha' hb'
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' hp_nd
  have hv_mem : v ∈ p.support := by
    rw [hp_sup]; exact List.mem_append_right _ List.mem_cons_self
  exact ⟨hxy, p, hp, hv_mem, hvx, hvy⟩

private lemma tree_branch_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v x : V} (hvx : x ≠ v) :
    ∃ (u : V) (_ : T.Adj v u) (r : T.Walk u x), r.IsPath ∧ v ∉ r.support := by
  rcases (hT.connected.preconnected v x).exists_isPath with ⟨p, hp⟩
  cases p with
  | nil => exact (hvx rfl).elim
  | @cons v u x hvu r =>
    have hnd : (v :: r.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
    exact ⟨u, hvu, r, hp.of_cons, (List.nodup_cons.1 hnd).1⟩

/-- **Hasunuma's internal-vertex criterion**: a family `T : Fin k → SimpleGraph V` is a family of
`k` completely independent spanning trees of `G` if and only if each `T i` is a spanning tree of
`G`, the trees `T i` are pairwise edge-disjoint, and their internal-vertex sets are pairwise
disjoint. -/
theorem hasunuma_cist_iff {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (T : Fin k → SimpleGraph V) :
    IsCISTFamily G T ↔
      (∀ i : Fin k, IsSpanningTree G (T i)) ∧
      (∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ ⦃i j : Fin k⦄, i ≠ j → ∀ v : V,
        ¬ (IsInternalVertex (T i) v ∧ IsInternalVertex (T j) v)) := by
  constructor
  · rintro ⟨hsp, hdisj⟩
    refine ⟨hsp, ?_, ?_⟩
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      intro x y hxi hxj
      have hxy : x ≠ y := (T i).ne_of_adj hxi
      let pi : (T i).Walk x y := SimpleGraph.Walk.cons hxi SimpleGraph.Walk.nil
      let pj : (T j).Walk x y := SimpleGraph.Walk.cons hxj SimpleGraph.Walk.nil
      have hpi : pi.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [pi, hxy])
      have hpj : pj.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [pj, hxy])
      exact (hdisj hij hxy pi pj hpi hpj).1 s(x, y) (by simp [pi]) (by simp [pj])
    · intro i j hij v ⟨⟨a₁, a₂, ha, hva₁, hva₂⟩, ⟨b₁, b₂, hb, hvb₁, hvb₂⟩⟩
      have hTi : (T i).IsTree := (hsp i).2
      have hTj : (T j).IsTree := (hsp j).2
      have hb₁v : b₁ ≠ v := (T j).ne_of_adj hvb₁.symm
      have hb₂v : b₂ ≠ v := (T j).ne_of_adj hvb₂.symm
      rcases tree_branch_root hTi hb₁v with ⟨u₁, hu₁, r₁, hr₁, hv₁⟩
      rcases tree_branch_root hTi hb₂v with ⟨u₂, hu₂, r₂, hr₂, hv₂⟩
      by_cases hu : u₁ = u₂
      · subst hu
        obtain ⟨a, hva, hau⟩ : ∃ a : V, (T i).Adj v a ∧ a ≠ u₁ := by
          by_cases h1 : a₁ = u₁
          · exact ⟨a₂, hva₂, fun h2 => ha (h1.trans h2.symm)⟩
          · exact ⟨a₁, hva₁, h1⟩
        have hav : a ≠ v := (T i).ne_of_adj hva.symm
        rcases tree_branch_root hTj hav with ⟨w, hw, rw', hrw', hvw'⟩
        obtain ⟨b, hvb, hwb, rb, hrb, hvb_not⟩ :
            ∃ (b : V) (_ : (T j).Adj v b), w ≠ b ∧
              ∃ rb : (T i).Walk u₁ b, rb.IsPath ∧ v ∉ rb.support := by
          by_cases h1 : w = b₁
          · exact ⟨b₂, hvb₂, fun h2 => hb (h1.symm.trans h2), r₂, hr₂, hv₂⟩
          · exact ⟨b₁, hvb₁, h1, r₁, hr₁, hv₁⟩
        rcases tree_branch_walk_passes_through hTi hva hu₁ hau
          SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp [hav.symm])
          rb hrb hvb_not with ⟨hab, pi, hpi, hvi, hvna, hvnb⟩
        rcases tree_branch_walk_passes_through hTj hw hvb hwb
          rw' hrw' hvw'
          SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
          (by simp [(T j).ne_of_adj hvb]) with ⟨_, pj, hpj, hvj, _, _⟩
        rcases (hdisj hij hab pi pj hpi hpj).2 v hvi hvj with h | h
        · exact hvna h
        · exact hvnb h
      · rcases tree_branch_walk_passes_through hTi hu₁ hu₂ hu r₁ hr₁ hv₁ r₂ hr₂ hv₂
          with ⟨_, pi, hpi, hvi, hvnb₁, hvnb₂⟩
        rcases tree_branch_walk_passes_through hTj hvb₁ hvb₂ hb
          SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp [hb₁v.symm])
          SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp [hb₂v.symm])
          with ⟨_, pj, hpj, hvj, _, _⟩
        rcases (hdisj hij hb pi pj hpi hpj).2 v hvi hvj with h | h
        · exact hvnb₁ h
        · exact hvnb₂ h
  · rintro ⟨hsp, hedg, hint⟩
    refine ⟨hsp, fun i j hij x y _ p q hp hq => ⟨?_, ?_⟩⟩
    · intro e hep heq
      induction e using Sym2.ind with
      | _ a b =>
        exact (hedg hij).le_bot ⟨adj_of_mem_walk_edges hep, adj_of_mem_walk_edges heq⟩
    · intro v hvp hvq
      by_contra hnot
      have hvx : v ≠ x := fun h => hnot (Or.inl h)
      have hvy : v ≠ y := fun h => hnot (Or.inr h)
      exact hint hij v
        ⟨isInternalVertex_of_mem_path_interior hp hvp hvx hvy,
         isInternalVertex_of_mem_path_interior hq hvq hvx hvy⟩

private lemma isInternalVertex_iff_two_le_degree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V) :
    IsInternalVertex T v ↔ 2 ≤ T.degree v := by
  classical
  constructor
  · rintro ⟨a, b, hab, hva, hvb⟩
    rw [← T.card_neighborFinset_eq_degree v]
    have hsub : ({a, b} : Finset V) ⊆ T.neighborFinset v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (T.mem_neighborFinset v z).2 hva
      · exact (T.mem_neighborFinset v z).2 hvb
    have hc : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
    exact hc ▸ Finset.card_le_card hsub
  · intro h2
    rw [← T.card_neighborFinset_eq_degree v] at h2
    rcases Finset.one_lt_card.1 (Nat.lt_of_lt_of_le (by omega) h2) with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, b, hab, (T.mem_neighborFinset v a).1 ha, (T.mem_neighborFinset v b).1 hb⟩

private lemma iso_hasCISTs_imp {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (φ : GA ≃g GB) {k : ℕ} : HasCISTs GA k → HasCISTs GB k := by
  rintro ⟨T, hT⟩
  rcases (hasunuma_cist_iff GA T).1 hT with ⟨hsp, hedg, hint⟩
  let T' : Fin k → SimpleGraph B := fun i => SimpleGraph.comap φ.symm (T i)
  have hφ : ∀ i : Fin k, T i ≃g T' i := fun i =>
    { toEquiv := φ.toEquiv
      map_rel_iff' := by intro x y; simp [T'] }
  refine ⟨T', (hasunuma_cist_iff GB T').2 ⟨?_, ?_, ?_⟩⟩
  · intro i
    refine ⟨fun x y h => ?_, (hφ i).isTree_iff.1 (hsp i).2⟩
    exact (φ.symm.map_rel_iff).1 ((hsp i).1 h)
  · intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro x y hi hj
    exact (hedg hij).le_bot ⟨hi, hj⟩
  · intro i j hij v ⟨⟨a₁, a₂, ha, h₁, h₂⟩, ⟨b₁, b₂, hb, g₁, g₂⟩⟩
    exact hint hij (φ.symm v)
      ⟨⟨φ.symm a₁, φ.symm a₂, fun h => ha (φ.symm.injective h), h₁, h₂⟩,
       ⟨φ.symm b₁, φ.symm b₂, fun h => hb (φ.symm.injective h), g₁, g₂⟩⟩

private lemma iso_hasCISTs {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : HasCISTs G k ↔ HasCISTs H k :=
  ⟨iso_hasCISTs_imp e, iso_hasCISTs_imp e.symm⟩

private lemma tree_core_properties {V : Type*} {G T : SimpleGraph V}
    (hsp : IsSpanningTree G T) (h3 : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    let I : Set V := {v | IsInternalVertex T v}
    I.Nonempty ∧
    (∀ (u : V) (hu : u ∈ I) (v : V) (hv : v ∈ I), (G.induce I).Reachable ⟨u, hu⟩ ⟨v, hv⟩) ∧
    (∀ x : V, x ∉ I → ∃ u ∈ I, T.Adj x u) := by
  rcases h3 with ⟨a, b, c, hab, hac, hbc⟩
  have hT : T.IsTree := hsp.2
  have hconn : ∀ (u : V) (hu : IsInternalVertex T u) (v : V) (hv : IsInternalVertex T v),
      (G.induce {w | IsInternalVertex T w}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u hu v hv
    rcases (hT.connected.preconnected u v).exists_isPath with ⟨p, hp⟩
    have hmem : ∀ w ∈ p.support, IsInternalVertex T w := by
      intro w hw
      by_cases hwu : w = u
      · exact hwu ▸ hu
      · by_cases hwv : w = v
        · exact hwv ▸ hv
        · exact isInternalVertex_of_mem_path_interior hp hw hwu hwv
    have hwalk : ∀ {x y : V} (q : T.Walk x y)
        (hq : ∀ w ∈ q.support, IsInternalVertex T w),
        (G.induce {w | IsInternalVertex T w}).Reachable
          ⟨x, hq x q.start_mem_support⟩ ⟨y, hq y q.end_mem_support⟩ := by
      intro x y q hq
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x m y hxm rest ih =>
        have hstep : (G.induce {w | IsInternalVertex T w}).Adj
            ⟨x, hq x (by simp [SimpleGraph.Walk.support_cons])⟩
            ⟨m, hq m (by simp [SimpleGraph.Walk.support_cons])⟩ := hsp.1 hxm
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih (fun w hw => hq w (by simp [SimpleGraph.Walk.support_cons, hw])))
    exact hwalk p hmem
  have hdom : ∀ x : V, ¬ IsInternalVertex T x → ∃ u : V, IsInternalVertex T u ∧ T.Adj x u := by
    intro x hx
    obtain ⟨y, hyx⟩ : ∃ y : V, y ≠ x := by
      by_cases h : a = x
      · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
      · exact ⟨a, h⟩
    rcases (hT.connected.preconnected x y).exists_isPath with ⟨p, hp⟩
    cases p with
    | nil => exact (hyx rfl).elim
    | @cons x u y hxu rest =>
      refine ⟨u, ?_, hxu⟩
      obtain ⟨z, hzx, hzu⟩ : ∃ z : V, z ≠ x ∧ z ≠ u := by
        by_cases hax : a = x
        · by_cases hbu : b = u
          · exact ⟨c, fun h => hac (hax.trans h.symm), fun h => hbc (hbu.trans h.symm)⟩
          · exact ⟨b, fun h => hab (hax.trans h.symm), hbu⟩
        · by_cases hau : a = u
          · by_cases hbx : b = x
            · exact ⟨c, fun h => hbc (hbx.trans h.symm), fun h => hac (hau.trans h.symm)⟩
            · exact ⟨b, hbx, fun h => hab (hau.trans h.symm)⟩
          · exact ⟨a, hax, hau⟩
      rcases (hT.connected.preconnected u z).exists_isPath with ⟨q, hq⟩
      cases q with
      | nil => exact (hzu rfl).elim
      | @cons u w z huw qrest =>
        by_cases hwx : w = x
        · subst hwx
          cases qrest with
          | nil => exact (hzx rfl).elim
          | @cons x t z hxt _ =>
            have htu : t ≠ u := fun h => by
              subst h
              have hnd := hq.support_nodup
              simp [SimpleGraph.Walk.support_cons] at hnd
            exact (hx ⟨u, t, htu.symm, hxu, hxt⟩).elim
        · exact ⟨x, w, (Ne.symm hwx), hxu.symm, huw⟩
  have hne : ({v : V | IsInternalVertex T v}).Nonempty := by
    by_cases ha' : IsInternalVertex T a
    · exact ⟨a, ha'⟩
    · rcases hdom a ha' with ⟨u, hu, _⟩
      exact ⟨u, hu⟩
  exact ⟨hne, fun u hu v hv => hconn u hu v hv, hdom⟩

private lemma isSpanningTree_attachLeaves {V : Type*} {G : SimpleGraph V}
    (I : Set V) (hne : I.Nonempty) (C : SimpleGraph I)
    (hCsp : IsSpanningTree (G.induce I) C)
    (par : ∀ x : V, x ∉ I → I)
    (hpar : ∀ (x : V) (hx : x ∉ I), G.Adj x (par x hx).1) :
    ∃ T : SimpleGraph V,
      IsSpanningTree G T ∧
      (∀ u v : V, T.Adj u v ↔
        (∃ (hu : u ∈ I) (hv : v ∈ I), C.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (∃ (hu : u ∉ I), v = (par u hu).1) ∨
        (∃ (hv : v ∉ I), u = (par v hv).1)) ∧
      (∀ v : V, IsInternalVertex T v → v ∈ I) := by
  let adj : V → V → Prop := fun u v =>
    (∃ (hu : u ∈ I) (hv : v ∈ I), C.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
    (∃ (hu : u ∉ I), v = (par u hu).1) ∨
    (∃ (hv : v ∉ I), u = (par v hv).1)
  let T : SimpleGraph V :=
    { Adj := adj
      symm := ⟨fun u v h => by
        rcases h with ⟨hu, hv, hc⟩ | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact Or.inl ⟨hv, hu, hc.symm⟩
        · exact Or.inr (Or.inr ⟨hu, rfl⟩)
        · exact Or.inr (Or.inl ⟨hv, rfl⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hu, _, hc⟩ | ⟨hu, heq⟩ | ⟨hu, heq⟩
        · exact C.ne_of_adj hc rfl
        · exact hu (heq.symm ▸ (par u hu).2)
        · exact hu (heq.symm ▸ (par u hu).2)⟩ }
  have hle : T ≤ G := by
    intro u v h
    rcases h with ⟨hu, hv, hc⟩ | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hCsp.1 hc
    · exact hpar u hu
    · exact (hpar v hv).symm
  have hleaf_unique : ∀ {x y : V} (hx : x ∉ I), T.Adj x y → y = (par x hx).1 := by
    intro x y hx h
    rcases h with ⟨hxI, _, _⟩ | ⟨_, rfl⟩ | ⟨hy, rfl⟩
    · exact (hx hxI).elim
    · rfl
    · exact (hx (par y hy).2).elim
  have hint : ∀ v : V, IsInternalVertex T v → v ∈ I := by
    intro v ⟨a, b, hab, hva, hvb⟩
    by_contra hv
    exact hab ((hleaf_unique hv hva).trans (hleaf_unique hv hvb).symm)
  have hreach_core : ∀ (u v : I), T.Reachable u.1 v.1 := by
    intro u v
    rcases hCsp.2.connected.preconnected u v with ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      exact (SimpleGraph.Adj.reachable (Or.inl ⟨a.2, b.2, hab⟩)).trans ih
  rcases hne with ⟨u₀, hu₀⟩
  have hconn : T.Connected :=
    { preconnected := fun x y => by
        have hrx : T.Reachable x u₀ := by
          by_cases hx : x ∈ I
          · exact hreach_core ⟨x, hx⟩ ⟨u₀, hu₀⟩
          · exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hx, rfl⟩))).trans
              (hreach_core (par x hx) ⟨u₀, hu₀⟩)
        have hry : T.Reachable y u₀ := by
          by_cases hy : y ∈ I
          · exact hreach_core ⟨y, hy⟩ ⟨u₀, hu₀⟩
          · exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hy, rfl⟩))).trans
              (hreach_core (par y hy) ⟨u₀, hu₀⟩)
        exact hrx.trans hry.symm
      nonempty := ⟨u₀⟩ }
  have hacyc : T.IsAcyclic := by
    intro v p hcyc
    have hlen3 : 3 ≤ p.length := hcyc.three_le_length
    have hallI : ∀ w ∈ p.support, w ∈ I := by
      intro w hw
      classical
      have hrot := hcyc.rotate hw
      have hl3 : 3 ≤ (p.rotate w hw).length := hrot.three_le_length
      cases hq : p.rotate w hw with
      | nil => simp [hq] at hl3
      | @cons w a _ hwa rest =>
        cases hr : rest.reverse with
        | nil =>
          have : rest.length = 0 := by
            simpa using congrArg SimpleGraph.Walk.length hr
          simp [hq, this] at hl3
        | @cons w b a hwb rtail =>
          have hab : a ≠ b := by
            intro heq; subst heq
            have hnd : rest.support.Nodup := by
              have := hrot.support_nodup
              simpa [hq, SimpleGraph.Walk.support_cons] using this
            have hrev : (SimpleGraph.Walk.cons hwb rtail).support.Nodup := by
              have : rest.support.reverse = (SimpleGraph.Walk.cons hwb rtail).support := by
                rw [← hr, SimpleGraph.Walk.support_reverse]
              exact this ▸ List.nodup_reverse.2 hnd
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hrev
            cases rtail with
            | nil =>
              have : rest.length = 1 := by
                simpa using congrArg SimpleGraph.Walk.length hr
              simp [hq, this] at hl3
            | @cons a d a had r2 =>
              exact (List.nodup_cons.1 hrev.2).1 r2.end_mem_support
          exact hint w ⟨a, b, hab, hwa, hwb⟩
    have liftWalk : ∀ {x y : V} (q : T.Walk x y) (hq : ∀ w ∈ q.support, w ∈ I),
        ∃ qC : C.Walk ⟨x, hq x q.start_mem_support⟩ ⟨y, hq y q.end_mem_support⟩,
          qC.support.map Subtype.val = q.support ∧ qC.length = q.length := by
      intro x y q hq
      induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp, rfl⟩
      | @cons x m y hxm rest ih =>
        have hxI : x ∈ I := hq x (by simp [SimpleGraph.Walk.support_cons])
        have hmI : m ∈ I := hq m (by simp [SimpleGraph.Walk.support_cons])
        have hCxm : C.Adj ⟨x, hxI⟩ ⟨m, hmI⟩ := by
          rcases hxm with ⟨_, _, hc⟩ | ⟨hnot, _⟩ | ⟨hnot, _⟩
          · exact hc
          · exact (hnot hxI).elim
          · exact (hnot hmI).elim
        rcases ih (fun w hw => hq w (by simp [SimpleGraph.Walk.support_cons, hw]))
          with ⟨rC, hrS, hrL⟩
        exact ⟨SimpleGraph.Walk.cons hCxm rC,
          by simp [SimpleGraph.Walk.support_cons, hrS], by simp [hrL]⟩
    rcases liftWalk p hallI with ⟨pC, hpS, hpL⟩
    have hne_nil : ¬ pC.Nil := by
      intro hn; have hn0 := SimpleGraph.Walk.length_eq_zero_iff.2 hn
      omega
    have hsup_nd : pC.support.tail.Nodup := by
      have h1 : (pC.support.tail.map Subtype.val).Nodup := by
        rw [List.map_tail, hpS]; exact hcyc.support_nodup
      exact List.Nodup.of_map Subtype.val h1
    have _ := hne_nil
    have hl3 : 3 ≤ pC.length := by
      have h1 := congrArg List.length hpS
      simp only [List.length_map, SimpleGraph.Walk.length_support] at h1
      have := hcyc.three_le_length; omega
    exact hCsp.2.isAcyclic pC (isCycle_of_support_nodup hl3 hsup_nd)
  exact ⟨T, ⟨hle, ⟨hconn, hacyc⟩⟩, fun _ _ => Iff.rfl, hint⟩

private lemma exists_spanning_tree_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ T : SimpleGraph V, IsSpanningTree G T := by
  classical
  cases nonempty_fintype V
  let P : ℕ → Prop := fun m =>
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Connected ∧ H.edgeFinset.card = m
  have hP : ∃ m : ℕ, P m := ⟨G.edgeFinset.card, G, le_rfl, hG, rfl⟩
  let m₀ := Nat.find hP
  rcases Nat.find_spec hP with ⟨T, hTG, hTconn, hTcard⟩
  refine ⟨T, hTG, hTconn, ?_⟩
  intro v p hcyc
  cases p with
  | nil => exact (hcyc.ne_nil rfl).elim
  | @cons v u _ hvu rest =>
    have hrest_not : s(v, u) ∉ rest.edges := by
      have hnd := hcyc.edges_nodup
      exact (List.nodup_cons.1 hnd).1
    let T' : SimpleGraph V := T.deleteEdges {s(v, u)}
    have hT'le : T' ≤ T := T.deleteEdges_le {s(v, u)}
    have hrest_T' : T'.Reachable u v := by
      have hlift : ∀ {a b : V} (q : T.Walk a b), s(v, u) ∉ q.edges → T'.Reachable a b := by
        intro a b q hnot
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c b hac r ih =>
          have hne : s(a, c) ≠ s(v, u) := fun h => hnot (h ▸ List.mem_cons_self)
          have hadj : T'.Adj a c :=
            T.deleteEdges_adj.2 ⟨hac, Set.notMem_singleton_iff.2 hne⟩
          exact (SimpleGraph.Adj.reachable hadj).trans
            (ih (fun h => hnot (List.mem_cons_of_mem _ h)))
      exact hlift rest hrest_not
    have hT'conn : T'.Connected :=
      { preconnected := fun x y => by
          rcases hTconn.preconnected x y with ⟨q⟩
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have hstep : T'.Reachable a b := by
              by_cases he : s(a, b) = s(v, u)
              · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hrest_T'.symm
                · exact hrest_T'
              · exact SimpleGraph.Adj.reachable
                  (T.deleteEdges_adj.2 ⟨hab, Set.notMem_singleton_iff.2 he⟩)
            exact hstep.trans ih
        nonempty := hTconn.nonempty }
    have hss : T'.edgeFinset ⊂ T.edgeFinset := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun e he => ?_, fun heq => ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact SimpleGraph.mem_edgeFinset.2 (hT'le (SimpleGraph.mem_edgeFinset.1 he))
      · have hmem : s(v, u) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.2 hvu
        rw [← heq] at hmem
        have hadj : T'.Adj v u := SimpleGraph.mem_edgeFinset.1 hmem
        exact (T.deleteEdges_adj.1 hadj).2 (Set.mem_singleton _)
    have hlt : T'.edgeFinset.card < Nat.find hP := by
      rw [← hTcard]; exact Finset.card_lt_card hss
    exact Nat.find_min hP hlt ⟨T', hT'le.trans hTG, hT'conn, by convert rfl⟩

private lemma exists_bicentered_bfs_tree {V : Type*} [Finite V] {G : SimpleGraph V}
    {r₀ r₁ : V} (hr : G.Adj r₀ r₁) {R : ℕ}
    (hdist : ∀ v : V,
      (∃ p : G.Walk v r₀, p.length ≤ R) ∨ (∃ p : G.Walk v r₁, p.length ≤ R)) :
    ∃ S : SimpleGraph V, IsSpanningTree G S ∧ HasDiameterAtMost S (2 * R + 1) := by
  cases nonempty_fintype V
  classical
  have hreachR : ∀ v : V, ∃ k : ℕ,
      (∃ p : G.Walk v r₀, p.length = k) ∨ (∃ p : G.Walk v r₁, p.length = k) := by
    intro v
    rcases hdist v with ⟨p, _⟩ | ⟨p, _⟩
    · exact ⟨p.length, Or.inl ⟨p, rfl⟩⟩
    · exact ⟨p.length, Or.inr ⟨p, rfl⟩⟩
  let d : V → ℕ := fun v => Nat.find (hreachR v)
  have hd_spec : ∀ v : V,
      (∃ p : G.Walk v r₀, p.length = d v) ∨ (∃ p : G.Walk v r₁, p.length = d v) :=
    fun v => Nat.find_spec (hreachR v)
  have hd_le : ∀ v : V, d v ≤ R := by
    intro v
    rcases hdist v with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact (Nat.find_min' (hreachR v) (Or.inl ⟨p, rfl⟩)).trans hp
    · exact (Nat.find_min' (hreachR v) (Or.inr ⟨p, rfl⟩)).trans hp
  have hd_zero_iff : ∀ v : V, d v = 0 ↔ v = r₀ ∨ v = r₁ := by
    intro v
    constructor
    · intro h0
      rcases hd_spec v with ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [h0] at hp; cases p with | nil => exact Or.inl rfl | cons => simp at hp
      · rw [h0] at hp; cases p with | nil => exact Or.inr rfl | cons => simp at hp
    · rintro (rfl | rfl)
      · exact Nat.eq_zero_of_le_zero
          (Nat.find_min' (hreachR v) (Or.inl ⟨SimpleGraph.Walk.nil, rfl⟩))
      · exact Nat.eq_zero_of_le_zero
          (Nat.find_min' (hreachR v) (Or.inr ⟨SimpleGraph.Walk.nil, rfl⟩))
  have hpar_ex : ∀ v : V, 0 < d v → ∃ u : V, G.Adj v u ∧ d u + 1 = d v := by
    intro v hpos
    rcases hd_spec v with ⟨p, hp⟩ | ⟨p, hp⟩
    · cases p with
      | nil => simp at hp; omega
      | @cons v u _ hvu rest =>
        refine ⟨u, hvu, ?_⟩
        have h1 : d u ≤ rest.length := Nat.find_min' (hreachR u) (Or.inl ⟨rest, rfl⟩)
        have h2 : d v ≤ d u + 1 := by
          rcases hd_spec u with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact Nat.find_min' (hreachR v)
              (Or.inl ⟨SimpleGraph.Walk.cons hvu q, by simp [hq]⟩)
          · exact Nat.find_min' (hreachR v)
              (Or.inr ⟨SimpleGraph.Walk.cons hvu q, by simp [hq]⟩)
        simp at hp; omega
    · cases p with
      | nil => simp at hp; omega
      | @cons v u _ hvu rest =>
        refine ⟨u, hvu, ?_⟩
        have h1 : d u ≤ rest.length := Nat.find_min' (hreachR u) (Or.inr ⟨rest, rfl⟩)
        have h2 : d v ≤ d u + 1 := by
          rcases hd_spec u with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact Nat.find_min' (hreachR v)
              (Or.inl ⟨SimpleGraph.Walk.cons hvu q, by simp [hq]⟩)
          · exact Nat.find_min' (hreachR v)
              (Or.inr ⟨SimpleGraph.Walk.cons hvu q, by simp [hq]⟩)
        simp at hp; omega
  let par : ∀ v : V, 0 < d v → V := fun v h => Classical.choose (hpar_ex v h)
  have hpar_adj : ∀ (v : V) (h : 0 < d v), G.Adj v (par v h) :=
    fun v h => (Classical.choose_spec (hpar_ex v h)).1
  have hpar_d : ∀ (v : V) (h : 0 < d v), d (par v h) + 1 = d v :=
    fun v h => (Classical.choose_spec (hpar_ex v h)).2
  let S : SimpleGraph V :=
    { Adj := fun x y =>
        s(x, y) = s(r₀, r₁) ∨
        (∃ hx : 0 < d x, y = par x hx) ∨
        (∃ hy : 0 < d y, x = par y hy)
      symm := ⟨fun x y h => by
        rcases h with he | h1 | h2
        · exact Or.inl (Sym2.eq_swap.trans he)
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)⟩
      loopless := ⟨fun x h => by
        rcases h with he | ⟨hx, heq⟩ | ⟨hx, heq⟩
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact G.ne_of_adj hr rfl
        · have := hpar_d x hx; rw [← heq] at this; omega
        · have := hpar_d x hx; rw [← heq] at this; omega⟩ }
  have hSle : S ≤ G := by
    intro x y h
    rcases h with he | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · exact hr.symm
    · exact hpar_adj x hx
    · exact (hpar_adj y hy).symm
  have hto_root : ∀ m : ℕ, ∀ v : V, d v = m →
      (∃ p : S.Walk v r₀, p.length = m) ∨ (∃ p : S.Walk v r₁, p.length = m) := by
    intro m
    induction m with
    | zero =>
      intro v hv
      rcases (hd_zero_iff v).1 hv with rfl | rfl
      · exact Or.inl ⟨SimpleGraph.Walk.nil, rfl⟩
      · exact Or.inr ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ m ih =>
      intro v hv
      have hpos : 0 < d v := by omega
      have hadj : S.Adj v (par v hpos) := Or.inr (Or.inl ⟨hpos, rfl⟩)
      have hdm : d (par v hpos) = m := by have := hpar_d v hpos; omega
      rcases ih (par v hpos) hdm with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact Or.inl ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩
      · exact Or.inr ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩
  have hrr : S.Adj r₀ r₁ := Or.inl rfl
  have hdiam : HasDiameterAtMost S (2 * R + 1) := by
    intro x y
    have hdx := hd_le x
    have hdy := hd_le y
    rcases hto_root (d x) x rfl with ⟨px, hpx⟩ | ⟨px, hpx⟩ <;>
      rcases hto_root (d y) y rfl with ⟨py, hpy⟩ | ⟨py, hpy⟩
    · exact ⟨px.append py.reverse, by simp [hpx, hpy]; omega⟩
    · exact ⟨px.append (SimpleGraph.Walk.cons hrr py.reverse), by simp [hpx, hpy]; omega⟩
    · exact ⟨px.append (SimpleGraph.Walk.cons hrr.symm py.reverse), by simp [hpx, hpy]; omega⟩
    · exact ⟨px.append py.reverse, by simp [hpx, hpy]; omega⟩
  have hconn : S.Connected :=
    { preconnected := fun x y => let ⟨p, _⟩ := hdiam x y; ⟨p⟩
      nonempty := ⟨r₀⟩ }
  have hacyc : S.IsAcyclic := by
    intro v p hcyc
    have hne : p.support ≠ [] := SimpleGraph.Walk.support_ne_nil p
    let supF : Finset V := p.support.toFinset
    have hsup_ne : supF.Nonempty := ⟨v, List.mem_toFinset.2 p.start_mem_support⟩
    obtain ⟨w, hwF, hwmax⟩ : ∃ w ∈ supF, ∀ z ∈ supF, d z ≤ d w := by
      rcases Finset.exists_max_image supF d hsup_ne with ⟨w, hw, hm⟩
      exact ⟨w, hw, hm⟩
    have hw : w ∈ p.support := List.mem_toFinset.1 hwF
    have hrot := hcyc.rotate hw
    have hl3 : 3 ≤ (p.rotate w hw).length := hrot.three_le_length
    have hsup_sub : ∀ z ∈ (p.rotate w hw).support, d z ≤ d w := by
      intro z hz
      exact hwmax z (List.mem_toFinset.2 (mem_support_of_mem_rotate p hw hz))
    cases hq : p.rotate w hw with
    | nil => simp [hq] at hl3
    | @cons w a _ hwa rest =>
      cases hr : rest.reverse with
      | nil =>
        have : rest.length = 0 := by simpa using congrArg SimpleGraph.Walk.length hr
        simp [hq, this] at hl3
      | @cons w b a hwb rtail =>
        have hab : a ≠ b := by
          intro heq; subst heq
          have hnd : rest.support.Nodup := by
            simpa [hq, SimpleGraph.Walk.support_cons] using hrot.support_nodup
          have hrev : (SimpleGraph.Walk.cons hwb rtail).support.Nodup := by
            have h1 : rest.support.reverse = (SimpleGraph.Walk.cons hwb rtail).support := by
              rw [← hr, SimpleGraph.Walk.support_reverse]
            exact h1 ▸ List.nodup_reverse.2 hnd
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hrev
          cases rtail with
          | nil =>
            have : rest.length = 1 := by simpa using congrArg SimpleGraph.Walk.length hr
            simp [hq, this] at hl3
          | @cons a z a _ r2 =>
            exact (List.nodup_cons.1 hrev.2).1 r2.end_mem_support
        have ha_le : d a ≤ d w := hsup_sub a (by simp [hq, SimpleGraph.Walk.support_cons])
        have hb_le : d b ≤ d w := by
          refine hsup_sub b ?_
          have hb_rest : b ∈ rest.support := by
            rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hr]
            simp [SimpleGraph.Walk.support_cons]
          simp [hq, SimpleGraph.Walk.support_cons, hb_rest]
        by_cases hdw : d w = 0
        · have hda : d a = 0 := by omega
          have hdb : d b = 0 := by omega
          have hw01 := (hd_zero_iff w).1 hdw
          have ha01 := (hd_zero_iff a).1 hda
          have hb01 := (hd_zero_iff b).1 hdb
          have hwa_ne : w ≠ a := S.ne_of_adj hwa
          have hwb_ne : w ≠ b := S.ne_of_adj hwb
          rcases hw01 with rfl | rfl <;> rcases ha01 with rfl | rfl <;>
            rcases hb01 with rfl | rfl <;>
              first | exact hwa_ne rfl | exact hwb_ne rfl | exact hab rfl
        · have hpos : 0 < d w := Nat.pos_of_ne_zero hdw
          have hdown : ∀ {z : V}, S.Adj w z → d z ≤ d w → z = par w hpos := by
            intro z hwz hle
            rcases hwz with he | ⟨_, rfl⟩ | ⟨hz, rfl⟩
            · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hdw ((hd_zero_iff w).2 (Or.inl rfl))).elim
              · exact (hdw ((hd_zero_iff w).2 (Or.inr rfl))).elim
            · rfl
            · have := hpar_d z hz; omega
          exact hab ((hdown hwa ha_le).trans (hdown hwb hb_le).symm)
  exact ⟨S, ⟨hSle, ⟨hconn, hacyc⟩⟩, hdiam⟩

/-! ## Section 2: Bitwise XOR geometry and the affine-span dichotomy on `Q_n` -/

private def bitZero (n : ℕ) : Fin n → Bool := fun _ => false

private def bitFlip {n : ℕ} (u : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !(u j) else u j

private lemma bitXor_self {n : ℕ} (u : Fin n → Bool) : bitXor u u = bitZero n := by
  funext i; simp [bitXor, bitZero]

private lemma bitXor_comm {n : ℕ} (u v : Fin n → Bool) : bitXor u v = bitXor v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

private lemma bitXor_assoc {n : ℕ} (u v w : Fin n → Bool) :
    bitXor (bitXor u v) w = bitXor u (bitXor v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

private lemma bitXor_zero {n : ℕ} (u : Fin n → Bool) : bitXor u (bitZero n) = u := by
  funext i; simp [bitXor, bitZero]

private lemma zero_bitXor {n : ℕ} (u : Fin n → Bool) : bitXor (bitZero n) u = u := by
  funext i; simp [bitXor, bitZero]

private lemma bitXor_cancel_left {n : ℕ} (a u : Fin n → Bool) :
    bitXor a (bitXor a u) = u := by
  rw [← bitXor_assoc, bitXor_self, zero_bitXor]

private lemma bitXor_cancel_right {n : ℕ} (u a : Fin n → Bool) :
    bitXor (bitXor u a) a = u := by
  rw [bitXor_assoc, bitXor_self, bitXor_zero]

private lemma hypercube_adj_bitFlip {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    (hypercube n).Adj u (bitFlip u i) :=
  ⟨i, by simp [bitFlip], fun j hji => by simp [bitFlip, hji]⟩

private lemma hypercube_adj_iff_bitFlip {n : ℕ} {u v : Fin n → Bool} :
    (hypercube n).Adj u v ↔ ∃ i : Fin n, v = bitFlip u i := by
  constructor
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simp only [bitFlip, ↓reduceIte]; revert hi; cases u j <;> cases v j <;> simp
    · simp [bitFlip, hji, (hj j hji).symm]
  · rintro ⟨i, rfl⟩; exact hypercube_adj_bitFlip u i

private lemma bitXor_bitFlip {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    bitXor u (bitFlip u i) = bitSingle i := by
  funext j
  by_cases h : j = i
  · subst h; cases u j <;> simp [bitXor, bitFlip, bitSingle]
  · cases u j <;> simp [bitXor, bitFlip, bitSingle, h]

private lemma hypercube_adj_bitXor_right {n : ℕ} (a u v : Fin n → Bool) :
    (hypercube n).Adj (bitXor u a) (bitXor v a) ↔ (hypercube n).Adj u v := by
  constructor <;> rintro ⟨i, hi, hj⟩ <;> refine ⟨i, ?_, fun j hji => ?_⟩
  · intro heq; exact hi (by simp [bitXor, heq])
  · have h := hj j hji; dsimp [bitXor] at h
    revert h; cases u j <;> cases v j <;> cases a j <;> simp
  · dsimp [bitXor]; revert hi; cases u i <;> cases v i <;> cases a i <;> simp
  · simp [bitXor, hj j hji]

private def bitDot : ∀ {n : ℕ}, (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, c, x => xor (c 0 && x 0) (bitDot (Fin.tail c) (Fin.tail x))

private lemma bitDot_bitXor_right : ∀ {n : ℕ} (c x y : Fin n → Bool),
    bitDot c (bitXor x y) = xor (bitDot c x) (bitDot c y)
  | 0, _, _, _ => rfl
  | m + 1, c, x, y => by
    have htail : Fin.tail (bitXor x y) = bitXor (Fin.tail x) (Fin.tail y) := rfl
    simp only [bitDot, htail, bitDot_bitXor_right (n := m)]
    have h0 : (c 0 && (bitXor x y) 0) = xor (c 0 && x 0) (c 0 && y 0) := by
      dsimp [bitXor]; cases c 0 <;> cases x 0 <;> cases y 0 <;> rfl
    rw [h0]
    cases (c 0 && x 0) <;> cases (c 0 && y 0) <;>
      cases bitDot (Fin.tail c) (Fin.tail x) <;>
      cases bitDot (Fin.tail c) (Fin.tail y) <;> rfl

private lemma bitDot_bitSingle : ∀ {n : ℕ} (c : Fin n → Bool) (i : Fin n),
    bitDot c (bitSingle i) = c i
  | 0, _, i => Fin.elim0 i
  | m + 1, c, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · have htail : ∀ k : Fin m, Fin.tail (bitSingle (0 : Fin (m + 1))) k = false := by
        intro k; simp [Fin.tail, bitSingle, Fin.succ_ne_zero]
      have hzero : ∀ {t : ℕ} (a : Fin t → Bool), bitDot a (bitZero t) = false := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro a; dsimp only [bitDot, bitZero]; rw [Bool.and_false, Bool.false_xor];
            exact iht (Fin.tail a)
      have heq : Fin.tail (bitSingle (0 : Fin (m + 1))) = bitZero m := funext htail
      simp [bitDot, heq, hzero, bitSingle]
    · have h0 : bitSingle j.succ 0 = false := by simp [bitSingle, (Fin.succ_ne_zero j).symm]
      have htail : Fin.tail (bitSingle j.succ) = bitSingle j := by
        funext k; simp [Fin.tail, bitSingle, Fin.succ_inj]
      simp only [bitDot, h0, htail, Bool.and_false, Bool.false_xor]
      exact bitDot_bitSingle (Fin.tail c) j

private lemma exists_nonzero_annihilator :
    ∀ {n : ℕ} (H : Set (Fin n → Bool)),
      bitZero n ∈ H → (∀ ⦃x y⦄, x ∈ H → y ∈ H → bitXor x y ∈ H) →
      (∃ z : Fin n → Bool, z ∉ H) →
      ∃ c : Fin n → Bool, c ≠ bitZero n ∧ ∀ x ∈ H, bitDot c x = false
  | 0, H, h0, _, ⟨z, hz⟩ => by
    have : z = bitZero 0 := funext fun i => Fin.elim0 i
    exact (hz (this ▸ h0)).elim
  | m + 1, H, h0, hadd, ⟨z, hz⟩ => by
    let H₀ : Set (Fin m → Bool) := {y | Fin.cons false y ∈ H}
    have h0₀ : bitZero m ∈ H₀ := by
      have : (Fin.cons false (bitZero m) : Fin (m + 1) → Bool) = bitZero (m + 1) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      change Fin.cons false (bitZero m) ∈ H; rwa [this]
    have hadd₀ : ∀ ⦃a b : Fin m → Bool⦄, a ∈ H₀ → b ∈ H₀ → bitXor a b ∈ H₀ := by
      intro a b ha hb
      have : (Fin.cons false (bitXor a b) : Fin (m + 1) → Bool) =
          bitXor (Fin.cons false a) (Fin.cons false b) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      change Fin.cons false (bitXor a b) ∈ H; rw [this]; exact hadd ha hb
    by_cases hfull : ∃ w : Fin m → Bool, w ∉ H₀
    · rcases exists_nonzero_annihilator H₀ h0₀ hadd₀ hfull with ⟨c₀, hc₀, hann₀⟩
      by_cases hex1 : ∃ x₁ ∈ H, x₁ 0 = true
      · rcases hex1 with ⟨x₁, hx₁, hx₁0⟩
        let b₁ : Bool := bitDot c₀ (Fin.tail x₁)
        let c : Fin (m + 1) → Bool := Fin.cons b₁ c₀
        have hcne : c ≠ bitZero (m + 1) := by
          intro h; refine hc₀ (funext fun j => ?_)
          exact congrFun h j.succ
        refine ⟨c, hcne, fun x hx => ?_⟩
        cases hx0 : x 0
        · have hmem : Fin.tail x ∈ H₀ := by
            have heq : Fin.cons false (Fin.tail x) = x := by
              funext i; refine Fin.cases hx0.symm (fun _ => rfl) i
            change Fin.cons false (Fin.tail x) ∈ H; rwa [heq]
          simp [bitDot, c, hx0, hann₀ (Fin.tail x) hmem]
        · have hmem : bitXor (Fin.tail x) (Fin.tail x₁) ∈ H₀ := by
            have heq : Fin.cons false (bitXor (Fin.tail x) (Fin.tail x₁)) = bitXor x x₁ := by
              funext i; refine Fin.cases (by simp [bitXor, hx0, hx₁0]) (fun _ => rfl) i
            change Fin.cons false (bitXor (Fin.tail x) (Fin.tail x₁)) ∈ H
            rw [heq]; exact hadd hx hx₁
          have hd := hann₀ _ hmem
          rw [bitDot_bitXor_right] at hd
          simp only [bitDot, c, Fin.cons_zero, Fin.tail_cons, hx0, Bool.and_true]
          change xor b₁ (bitDot c₀ (Fin.tail x)) = false
          rw [Bool.xor_comm]; exact hd
      · let c : Fin (m + 1) → Bool := Fin.cons false c₀
        have hcne : c ≠ bitZero (m + 1) := fun h =>
          hc₀ (funext fun j => congrFun h j.succ)
        refine ⟨c, hcne, fun x hx => ?_⟩
        have hx0 : x 0 = false := by
          cases h : x 0
          · rfl
          · exact (hex1 ⟨x, hx, h⟩).elim
        have hmem : Fin.tail x ∈ H₀ := by
          have heq : Fin.cons false (Fin.tail x) = x := by
            funext i; refine Fin.cases hx0.symm (fun _ => rfl) i
          change Fin.cons false (Fin.tail x) ∈ H; rwa [heq]
        simp [bitDot, c, hx0, hann₀ (Fin.tail x) hmem]
    · have hall₀ : ∀ w : Fin m → Bool, Fin.cons false w ∈ H := fun w =>
        Classical.byContradiction fun hw => hfull ⟨w, hw⟩
      have hno1 : ∀ x ∈ H, x 0 = false := by
        intro x hx
        cases hx0 : x 0
        · rfl
        · exfalso; refine hz ?_
          cases hz0 : z 0
          · have heq : Fin.cons false (Fin.tail z) = z := by
              funext i; refine Fin.cases hz0.symm (fun _ => rfl) i
            exact heq ▸ hall₀ (Fin.tail z)
          · have h1 := hall₀ (bitXor (Fin.tail z) (Fin.tail x))
            have heq : bitXor (Fin.cons false (bitXor (Fin.tail z) (Fin.tail x))) x = z := by
              funext i
              refine Fin.cases (by simp [bitXor, hx0, hz0]) (fun j => ?_) i
              change xor (xor (z j.succ) (x j.succ)) (x j.succ) = z j.succ
              cases z j.succ <;> cases x j.succ <;> rfl
            exact heq ▸ hadd h1 hx
      let c : Fin (m + 1) → Bool := Fin.cons true (bitZero m)
      have hcne : c ≠ bitZero (m + 1) := fun h => by
        have := congrFun h 0; simp [c, bitZero] at this
      have hzero : ∀ {t : ℕ} (a : Fin t → Bool), bitDot (bitZero t) a = false := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro a; dsimp only [bitDot, bitZero]
          rw [Bool.false_and, Bool.false_xor]; exact iht (Fin.tail a)
      refine ⟨c, hcne, fun x hx => ?_⟩
      simp [bitDot, c, hno1 x hx, hzero]

private lemma hypercube_three_distinct {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b c : Fin n → Bool, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₀, i₁] at this
  refine ⟨bitZero n, bitSingle i₀, bitSingle i₁, ?_, ?_, ?_⟩
  · intro h; have := congrFun h i₀; simp [bitZero, bitSingle] at this
  · intro h; have := congrFun h i₁; simp [bitZero, bitSingle] at this
  · intro h; have := congrFun h i₀; simp [bitSingle, h01] at this

/-- **Affine-span dichotomy for hypercube spanning-tree cores**: for every `n ≥ 2` and every
spanning tree `T` of `Q_n`, the internal-vertex set `I = {u | IsInternalVertex T u}` is nonempty,
induces a connected subgraph of `Q_n`, dominates `Q_n`, and satisfies the dichotomy that either
its difference set `xorDiffSet I` generates all of `Fin n → Bool` under XOR, or `I` is an entire
coordinate hyperplane `{x | x j = r}` for some `j : Fin n` and `r : Bool`. -/
theorem hypercube_core_affine_dichotomy {n : ℕ} (hn : 2 ≤ n) {T : SimpleGraph (Fin n → Bool)}
    (hsp : IsSpanningTree (hypercube n) T) :
    let I : Set (Fin n → Bool) := {u | IsInternalVertex T u}
    I.Nonempty ∧
    ((hypercube n).induce I).Connected ∧
    (∀ x : Fin n → Bool, x ∈ I ∨ ∃ u ∈ I, (hypercube n).Adj x u) ∧
    ((∀ d : Fin n → Bool, XorSpan (xorDiffSet I) d) ∨
      ∃ (j : Fin n) (r : Bool), I = {x | x j = r}) := by
  rcases tree_core_properties hsp (hypercube_three_distinct hn) with ⟨hne, hreach, hdom⟩
  let I : Set (Fin n → Bool) := {u | IsInternalVertex T u}
  have hIconn : ((hypercube n).induce I).Connected :=
    { preconnected := fun a b => hreach a.1 a.2 b.1 b.2
      nonempty := let ⟨u₀, hu₀⟩ := hne; ⟨⟨u₀, hu₀⟩⟩ }
  have hIdom : ∀ x : Fin n → Bool, x ∈ I ∨ ∃ u ∈ I, (hypercube n).Adj x u := fun x => by
    by_cases hx : x ∈ I
    · exact Or.inl hx
    · rcases hdom x hx with ⟨u, hu, hxu⟩
      exact Or.inr ⟨u, hu, hsp.1 hxu⟩
  refine ⟨hne, hIconn, hIdom, ?_⟩
  by_cases hspan : ∀ d : Fin n → Bool, XorSpan (xorDiffSet I) d
  · exact Or.inl hspan
  · right
    have hnot : ∃ z : Fin n → Bool, ¬ XorSpan (xorDiffSet I) z := by
      by_contra hall
      exact hspan fun d => Classical.byContradiction fun hd => hall ⟨d, hd⟩
    rcases exists_nonzero_annihilator {d | XorSpan (xorDiffSet I) d}
      XorSpan.zero (fun _ _ hx hy => XorSpan.add hx hy) hnot with ⟨c, hcne, hann⟩
    rcases hne with ⟨u₀, hu₀⟩
    have hedge_fix : ∀ {a b : I}, ((hypercube n).induce I).Adj a b →
        ∀ j : Fin n, c j = true → a.1 j = b.1 j := by
      intro a b hab j hcj
      rcases hypercube_adj_iff_bitFlip.1 hab with ⟨i, hi⟩
      by_cases hji : j = i
      · subst hji
        have hmem : bitSingle j ∈ xorDiffSet I :=
          ⟨a.1, a.2, b.1, b.2, by have hi' : b.1 = bitFlip a.1 j := hi; rw [hi', bitXor_bitFlip]⟩
        have hd := hann (bitSingle j) (XorSpan.of_mem hmem)
        rw [bitDot_bitSingle, hcj] at hd
        cases hd
      · have := congrFun hi j; simpa [bitFlip, hji] using this.symm
    have hall_fix : ∀ u ∈ I, ∀ j : Fin n, c j = true → u j = u₀ j := by
      intro u hu j hcj
      rcases hreach u hu u₀ hu₀ with ⟨p⟩
      have hwalk : ∀ {a b : I}, ((hypercube n).induce I).Walk a b → a.1 j = b.1 j := by
        intro a b q
        induction q with
        | nil => rfl
        | @cons a m b ham _ ih => exact (hedge_fix ham j hcj).trans ih
      exact hwalk p
    obtain ⟨j₀, hcj₀⟩ : ∃ j : Fin n, c j = true := by
      by_contra hnone
      refine hcne (funext fun j => ?_)
      cases h : c j
      · rfl
      · exact (hnone ⟨j, h⟩).elim
    have huniq : ∀ j : Fin n, c j = true → j = j₀ := by
      intro j hcj
      by_contra hne_j
      let w : Fin n → Bool := bitFlip (bitFlip u₀ j₀) j
      have hwj₀ : w j₀ = !(u₀ j₀) := by simp [w, bitFlip, (Ne.symm hne_j)]
      have hwj : w j = !(u₀ j) := by simp [w, bitFlip, hne_j]
      rcases hIdom w with hwI | ⟨u, huI, hwu⟩
      · have := hall_fix w hwI j₀ hcj₀; rw [hwj₀] at this; cases u₀ j₀ <;> simp at this
      · rcases hwu with ⟨i, _, hij⟩
        by_cases hij₀ : j₀ = i
        · have hij' : j ≠ i := hij₀ ▸ hne_j
          have h1 := hij j hij'
          have h2 := hall_fix u huI j hcj
          rw [hwj, h2] at h1; cases u₀ j <;> simp at h1
        · have h1 := hij j₀ hij₀
          have h2 := hall_fix u huI j₀ hcj₀
          rw [hwj₀, h2] at h1; cases u₀ j₀ <;> simp at h1
    have _ := huniq
    refine ⟨j₀, u₀ j₀, Set.ext fun x => ⟨fun hx => hall_fix x hx j₀ hcj₀, fun hxj => ?_⟩⟩
    let y : Fin n → Bool := bitFlip x j₀
    have hyj : y j₀ = !(u₀ j₀) := by dsimp [y, bitFlip]; rw [if_pos rfl, hxj]
    rcases hIdom y with hyI | ⟨u, huI, hyu⟩
    · have := hall_fix y hyI j₀ hcj₀; rw [hyj] at this; cases u₀ j₀ <;> simp at this
    · rcases hyu with ⟨i, _, hij⟩
      have hij₀ : i = j₀ := by
        by_contra hne_i
        have h1 := hij j₀ (Ne.symm hne_i)
        rw [hyj, hall_fix u huI j₀ hcj₀] at h1
        cases u₀ j₀ <;> simp at h1
      subst hij₀
      have hux : u = x := funext fun t => by
        by_cases ht : t = i
        · subst ht; exact (hall_fix u huI t hcj₀).trans hxj.symm
        · have h1 := (hij t ht).symm; simp only [y, bitFlip, if_neg ht] at h1; exact h1
      exact hux ▸ huI

/-- **No proper affine subspace contains any hypercube CIST core**: for every `n ≥ 2`, `k ≥ 2`,
and `k`-CIST family `T` of `Q_n`, every tree `T i` has nonempty internal-vertex set `I_i` whose
difference set `xorDiffSet I_i` generates all of `Fin n → Bool` under XOR. -/
theorem hypercube_cist_cores_generate {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {T : Fin k → SimpleGraph (Fin n → Bool)} (hT : IsCISTFamily (hypercube n) T)
    (i : Fin k) :
    ({u | IsInternalVertex (T i) u}).Nonempty ∧
    ∀ d : Fin n → Bool, XorSpan (xorDiffSet {u | IsInternalVertex (T i) u}) d := by
  rcases (hasunuma_cist_iff (hypercube n) T).1 hT with ⟨hsp, hedg, hint⟩
  rcases hypercube_core_affine_dichotomy hn (hsp i) with ⟨hne, _, _, hspan | ⟨j₀, r, hI⟩⟩
  · exact ⟨hne, hspan⟩
  · exfalso
    obtain ⟨i', hii'⟩ : ∃ i' : Fin k, i ≠ i' := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => by
    have : (0 : ℕ) = 1 := (congrArg Fin.val h0).symm.trans (congrArg Fin.val h); omega⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases tree_core_properties (hsp i) (hypercube_three_distinct hn) with ⟨_, _, hdom_i⟩
    rcases tree_core_properties (hsp i') (hypercube_three_distinct hn) with ⟨_, _, hdom_i'⟩
    let x : Fin n → Bool := fun _ => r
    let y : Fin n → Bool := bitFlip x j₀
    have hy_not_i : ¬ IsInternalVertex (T i) y := by
      intro hy
      have : y j₀ = r := by
        have hm : y ∈ ({u | IsInternalVertex (T i) u} : Set _) := hy
        rw [hI] at hm; exact hm
      simp [y, x, bitFlip] at this
    rcases hdom_i y hy_not_i with ⟨u, huI, hyu⟩
    have huj : u j₀ = r := by
      have hm : u ∈ ({w | IsInternalVertex (T i) w} : Set _) := huI
      rw [hI] at hm; exact hm
    have hux : u = x := by
      rcases (hsp i).1 hyu with ⟨p, _, hp⟩
      have hpj : p = j₀ := by
        by_contra hne_p
        have h1 := hp j₀ (Ne.symm hne_p)
        simp [y, x, bitFlip, huj] at h1
      subst hpj
      funext t
      by_cases ht : t = p
      · subst ht; exact huj
      · have h1 := (hp t ht).symm; simp only [y, bitFlip, if_neg ht] at h1; exact h1
    have hadj_i : (T i).Adj x y := (hux ▸ hyu).symm
    have hx_i : IsInternalVertex (T i) x := by
      have hm : x ∈ ({w | x j₀ = r} : Set _) := rfl
      have hm' : x ∈ ({w | IsInternalVertex (T i) w} : Set _) := by rw [hI]; exact rfl
      have _ := hm; exact hm'
    have hx_not_i' : ¬ IsInternalVertex (T i') x := fun h => hint hii' x ⟨hx_i, h⟩
    rcases hdom_i' x hx_not_i' with ⟨v, hvI', hxv⟩
    have hvj : v j₀ = !r := by
      cases hv0 : v j₀
      · cases hr : r
        · exfalso
          have hvI : IsInternalVertex (T i) v := by
            change v ∈ {w | IsInternalVertex (T i) w}; rw [hI]; exact hv0.trans hr.symm
          exact hint hii' v ⟨hvI, hvI'⟩
        · rfl
      · cases hr : r
        · rfl
        · exfalso
          have hvI : IsInternalVertex (T i) v := by
            change v ∈ {w | IsInternalVertex (T i) w}; rw [hI]; exact hv0.trans hr.symm
          exact hint hii' v ⟨hvI, hvI'⟩
    have hvy : v = y := by
      rcases (hsp i').1 hxv with ⟨p, _, hp⟩
      have hpj : p = j₀ := by
        by_contra hne_p
        have h1 := hp j₀ (Ne.symm hne_p)
        simp [x, hvj] at h1
      subst hpj
      funext t
      by_cases ht : t = p
      · subst ht; simp [y, x, bitFlip, hvj]
      · have h1 := (hp t ht).symm; simpa [y, bitFlip, ht] using h1
    have hadj_i' : (T i').Adj x y := hvy ▸ hxv
    exact (hedg hii').le_bot ⟨hadj_i, hadj_i'⟩

/-! ## Section 3: Sharp `2 * n + 1` spanning-tree diameter for bipartite Cayley graphs on `𝔽₂ⁿ` -/

private instance instXorComm : Std.Commutative (xor : Bool → Bool → Bool) := ⟨Bool.xor_comm⟩

private instance instXorAssoc : Std.Associative (xor : Bool → Bool → Bool) := ⟨Bool.xor_assoc⟩

private def finsetBitXor {n : ℕ} (A : Finset (Fin n → Bool)) : Fin n → Bool :=
  fun i => A.fold xor false (fun x => x i)

private lemma finsetBitXor_empty {n : ℕ} :
    finsetBitXor (∅ : Finset (Fin n → Bool)) = bitZero n := rfl

private lemma finsetBitXor_insert {n : ℕ} [DecidableEq (Fin n → Bool)]
    {a : Fin n → Bool} {A : Finset (Fin n → Bool)} (ha : a ∉ A) :
    finsetBitXor (insert a A) = bitXor a (finsetBitXor A) := by
  funext i; dsimp only [finsetBitXor, bitXor]; exact Finset.fold_insert ha

private lemma finsetBitXor_union_disjoint {n : ℕ} [DecidableEq (Fin n → Bool)]
    {A B : Finset (Fin n → Bool)} (h : Disjoint A B) :
    finsetBitXor (A ∪ B) = bitXor (finsetBitXor A) (finsetBitXor B) := by
  induction A using Finset.induction_on with
  | empty => simp [finsetBitXor_empty, zero_bitXor]
  | @insert a A ha ih =>
    have haB : a ∉ B := Finset.disjoint_left.1 h (Finset.mem_insert_self a A)
    have hAB : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert a A) h
    rw [Finset.insert_union, finsetBitXor_insert (Finset.notMem_union.2 ⟨ha, haB⟩),
      finsetBitXor_insert ha, ih hAB, bitXor_assoc]

private lemma finsetBitXor_mem_xorSpan {n : ℕ} {S : Set (Fin n → Bool)}
    (A : Finset (Fin n → Bool)) (hA : ∀ a ∈ A, a ∈ S) :
    XorSpan S (finsetBitXor A) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact XorSpan.zero
  | @insert a A ha ih =>
    rw [finsetBitXor_insert ha]
    exact XorSpan.add (XorSpan.of_mem (hA a (Finset.mem_insert_self a A)))
      (ih fun b hb => hA b (Finset.mem_insert_of_mem hb))

private lemma xorSpan_eq_subset_sums {n : ℕ}
    (F : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    XorSpan (F : Set (Fin n → Bool)) x ↔ ∃ A ⊆ F, finsetBitXor A = x := by
  classical
  constructor
  · intro hx
    induction hx with
    | zero => exact ⟨∅, Finset.empty_subset F, rfl⟩
    | @of_mem a ha =>
      refine ⟨{a}, Finset.singleton_subset_iff.2 ha, ?_⟩
      rw [show ({a} : Finset _) = insert a ∅ from rfl,
        finsetBitXor_insert (Finset.notMem_empty a), finsetBitXor_empty, bitXor_zero]
    | add _ _ ih1 ih2 =>
      rcases ih1 with ⟨A, hAF, rfl⟩
      rcases ih2 with ⟨B, hBF, rfl⟩
      let C := (A \ B) ∪ (B \ A)
      have hCF : C ⊆ F := Finset.union_subset
        (Finset.sdiff_subset.trans hAF) (Finset.sdiff_subset.trans hBF)
      refine ⟨C, hCF, ?_⟩
      have hA : A = (A \ B) ∪ (A ∩ B) := by ext z; by_cases hz : z ∈ B <;> simp [hz]
      have hB : B = (B \ A) ∪ (A ∩ B) := by ext z; by_cases hz : z ∈ A <;> simp [hz, and_comm]
      have hdA : Disjoint (A \ B) (A ∩ B) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
      have hdB : Disjoint (B \ A) (A ∩ B) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1
      have hdC : Disjoint (A \ B) (B \ A) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
      rw [finsetBitXor_union_disjoint hdC]
      have hAx : finsetBitXor A = bitXor (finsetBitXor (A \ B)) (finsetBitXor (A ∩ B)) := by
        conv_lhs => rw [hA]
        exact finsetBitXor_union_disjoint hdA
      have hBx : finsetBitXor B = bitXor (finsetBitXor (B \ A)) (finsetBitXor (A ∩ B)) := by
        conv_lhs => rw [hB]
        exact finsetBitXor_union_disjoint hdB
      rw [hAx, hBx]
      funext i; dsimp [bitXor]
      cases finsetBitXor (A \ B) i <;> cases finsetBitXor (B \ A) i <;>
        cases finsetBitXor (A ∩ B) i <;> rfl
  · rintro ⟨A, hAF, rfl⟩
    exact finsetBitXor_mem_xorSpan A fun a ha => hAF ha

private lemma exists_short_xor_list {n : ℕ} {D : Set (Fin n → Bool)}
    (hgen : ∀ x : Fin n → Bool, XorSpan D x) :
    ∀ x : Fin n → Bool, ∃ l : List (Fin n → Bool),
      l.length ≤ n ∧ (∀ d ∈ l, d ∈ D) ∧ l.foldr bitXor (bitZero n) = x := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ F : Finset (Fin n → Bool), (∀ a ∈ F, a ∈ D) ∧ F.card = m ∧
      ∀ x : Fin n → Bool, XorSpan (F : Set (Fin n → Bool)) x
  have hP : ∃ m : ℕ, P m := by
    let Fall : Finset (Fin n → Bool) := Finset.univ.filter (fun a => a ∈ D)
    refine ⟨Fall.card, Fall, fun a ha => (Finset.mem_filter.1 ha).2, rfl, fun x => ?_⟩
    have hx := hgen x
    induction hx with
    | zero => exact XorSpan.zero
    | of_mem ha =>
      exact XorSpan.of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
    | add _ _ ih1 ih2 => exact XorSpan.add ih1 ih2
  let m₀ := Nat.find hP
  rcases Nat.find_spec hP with ⟨F, hFD, hFcard, hFspan⟩
  have hm₀_le : m₀ ≤ n := by
    by_contra hgt
    have hlt_card : Fintype.card (Fin n → Bool) < Fintype.card F.powerset := by
      rw [Fintype.card_coe, Finset.card_powerset, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, hFcard]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun A : F.powerset => finsetBitXor A.1) hlt_card
      with ⟨⟨A, hA⟩, ⟨B, hB⟩, hne, heq⟩
    have hAB : A ≠ B := fun h => hne (Subtype.ext h)
    let C := (A \ B) ∪ (B \ A)
    have hCne : C.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine hAB (Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
      · by_contra hzb
        have : z ∈ C := Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hz, hzb⟩)
        simp [hemp] at this
      · by_contra hza
        have : z ∈ C := Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hz, hza⟩)
        simp [hemp] at this
    have hCF : C ⊆ F := Finset.union_subset
      (Finset.sdiff_subset.trans (Finset.mem_powerset.1 hA))
      (Finset.sdiff_subset.trans (Finset.mem_powerset.1 hB))
    have hCzero : finsetBitXor C = bitZero n := by
      have hdC : Disjoint (A \ B) (B \ A) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
      have hAe : A = (A \ B) ∪ (A ∩ B) := by ext z; by_cases hz : z ∈ B <;> simp [hz]
      have hBe : B = (B \ A) ∪ (A ∩ B) := by ext z; by_cases hz : z ∈ A <;> simp [hz, and_comm]
      have hdA : Disjoint (A \ B) (A ∩ B) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
      have hdB : Disjoint (B \ A) (A ∩ B) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1
      have hAx : finsetBitXor A = bitXor (finsetBitXor (A \ B)) (finsetBitXor (A ∩ B)) := by
        conv_lhs => rw [hAe]
        exact finsetBitXor_union_disjoint hdA
      have hBx : finsetBitXor B = bitXor (finsetBitXor (B \ A)) (finsetBitXor (A ∩ B)) := by
        conv_lhs => rw [hBe]
        exact finsetBitXor_union_disjoint hdB
      have hsum : bitXor (finsetBitXor (A \ B)) (finsetBitXor (A ∩ B)) =
          bitXor (finsetBitXor (B \ A)) (finsetBitXor (A ∩ B)) := hAx.symm.trans (heq.trans hBx)
      rw [finsetBitXor_union_disjoint hdC]
      funext i
      have hi := congrFun hsum i
      dsimp [bitXor, bitZero] at hi ⊢
      revert hi
      cases finsetBitXor (A \ B) i <;> cases finsetBitXor (B \ A) i <;>
        cases finsetBitXor (A ∩ B) i <;> simp
    rcases hCne with ⟨d, hdC⟩
    have hdF : d ∈ F := hCF hdC
    let F' := F.erase d
    have hd_eq : d = finsetBitXor (C.erase d) := by
      have hins : insert d (C.erase d) = C := Finset.insert_erase hdC
      have h1 : finsetBitXor (insert d (C.erase d)) = bitZero n := by rwa [hins]
      rw [finsetBitXor_insert (Finset.notMem_erase d C)] at h1
      have h2 := congrArg (bitXor (finsetBitXor (C.erase d))) h1
      rw [bitXor_comm d, bitXor_cancel_left, bitXor_zero] at h2
      exact h2
    have hd_span : XorSpan (F' : Set (Fin n → Bool)) d := by
      rw [hd_eq]
      refine finsetBitXor_mem_xorSpan (C.erase d) fun z hz => ?_
      rcases Finset.mem_erase.1 hz with ⟨hzd, hzC⟩
      exact Finset.mem_erase.2 ⟨hzd, hCF hzC⟩
    have hF'span : ∀ x : Fin n → Bool, XorSpan (F' : Set (Fin n → Bool)) x := by
      intro x
      have hx := hFspan x
      induction hx with
      | zero => exact XorSpan.zero
      | @of_mem z hz =>
        by_cases hzd : z = d
        · exact hzd ▸ hd_span
        · exact XorSpan.of_mem (Finset.mem_erase.2 ⟨hzd, hz⟩)
      | add _ _ ih1 ih2 => exact XorSpan.add ih1 ih2
    have hF'card : F'.card < m₀ := by
      rw [Finset.card_erase_of_mem hdF, hFcard]
      have : 0 < m₀ := by omega
      omega
    exact Nat.find_min hP hF'card
      ⟨F', fun z hz => hFD z (Finset.mem_of_mem_erase hz), rfl, hF'span⟩
  intro x
  rcases (xorSpan_eq_subset_sums F x).1 (hFspan x) with ⟨A, hAF, rfl⟩
  have hAcard : A.card ≤ n := (Finset.card_le_card hAF).trans (hFcard ▸ hm₀_le)
  have htoList : ∀ B : Finset (Fin n → Bool), ∃ l : List (Fin n → Bool),
      l.length = B.card ∧ (∀ d ∈ l, d ∈ B) ∧ l.foldr bitXor (bitZero n) = finsetBitXor B := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact ⟨[], by simp, fun _ h => (List.not_mem_nil h).elim, rfl⟩
    | @insert a B ha ih =>
      rcases ih with ⟨l, hl, hmem, hsum⟩
      refine ⟨a :: l, by simp [hl, Finset.card_insert_of_notMem ha],
        fun d hd => by
          rcases List.mem_cons.1 hd with rfl | h
          · exact Finset.mem_insert_self d B
          · exact Finset.mem_insert_of_mem (hmem d h),
        by simp [List.foldr, hsum, finsetBitXor_insert ha]⟩
  rcases htoList A with ⟨l, hl, hmem, hsum⟩
  exact ⟨l, hl ▸ hAcard, fun d hd => hFD d (hAF (hmem d hd)), hsum⟩

private lemma xorSpan_translate_eq {n : ℕ} {I : Set (Fin n → Bool)} {g₀ : Fin n → Bool}
    (_ : g₀ ∈ I) (hgen : ∀ x : Fin n → Bool, XorSpan (xorDiffSet I) x) :
    ∀ x : Fin n → Bool, XorSpan {d | bitXor g₀ d ∈ I} x := by
  intro x
  have hx := hgen x
  induction hx with
  | zero => exact XorSpan.zero
  | @of_mem d hd =>
    rcases hd with ⟨u, hu, v, hv, rfl⟩
    have h1 : bitXor g₀ u ∈ {w | bitXor g₀ w ∈ I} := by
      change bitXor g₀ (bitXor g₀ u) ∈ I; rwa [bitXor_cancel_left]
    have h2 : bitXor g₀ v ∈ {w | bitXor g₀ w ∈ I} := by
      change bitXor g₀ (bitXor g₀ v) ∈ I; rwa [bitXor_cancel_left]
    have heq : bitXor (bitXor g₀ u) (bitXor g₀ v) = bitXor u v := by
      funext i; dsimp [bitXor]; cases g₀ i <;> cases u i <;> cases v i <;> rfl
    exact heq ▸ XorSpan.add (XorSpan.of_mem h1) (XorSpan.of_mem h2)
  | add _ _ ih1 ih2 => exact XorSpan.add ih1 ih2

/-- **Sharp `2 * n + 1` spanning-tree diameter for bipartite Cayley graphs on `𝔽₂ⁿ`**: for every
`n : ℕ` and every nonempty subset `I ⊆ (Fin n → Bool)` whose difference set `xorDiffSet I`
generates all of `Fin n → Bool` under XOR, `bipCayleyGraph n I` admits a spanning tree of diameter
at most `2 * n + 1`. -/
theorem bipCayley_spanning_tree_diameter (n : ℕ) {I : Set (Fin n → Bool)}
    (hne : I.Nonempty) (hgen : ∀ d : Fin n → Bool, XorSpan (xorDiffSet I) d) :
    ∃ S : SimpleGraph (Bool × (Fin n → Bool)),
      IsSpanningTree (bipCayleyGraph n I) S ∧ HasDiameterAtMost S (2 * n + 1) := by
  rcases hne with ⟨g₀, hg₀⟩
  let H := bipCayleyGraph n I
  let D₀ : Set (Fin n → Bool) := {d | bitXor g₀ d ∈ I}
  have hshort := exists_short_xor_list (xorSpan_translate_eq hg₀ hgen)
  have hwalk : ∀ (l : List (Fin n → Bool)), (∀ d ∈ l, d ∈ D₀) →
      ∀ (c : Bool) (a : Fin n → Bool),
        ∃ p : H.Walk (c, a)
          (xor c ((if l.length % 2 = 1 then true else false)),
            bitXor a (bitXor (if l.length % 2 = 1 then g₀ else bitZero n)
              (l.foldr bitXor (bitZero n)))),
          p.length = l.length := by
    intro l
    induction l with
    | nil =>
      intro _ c a
      have heq : (xor c false, bitXor a (bitXor (bitZero n) (bitZero n))) = (c, a) := by
        simp [bitXor_zero]
      exact heq.symm ▸ ⟨SimpleGraph.Walk.nil, rfl⟩
    | cons d tl ih =>
      intro hmem c a
      have hd : bitXor g₀ d ∈ I := hmem d List.mem_cons_self
      have hadj : H.Adj (c, a) (!c, bitXor a (bitXor g₀ d)) := by
        refine ⟨by cases c <;> simp, ?_⟩
        rw [bitXor_cancel_left]; exact hd
      rcases ih (fun z hz => hmem z (List.mem_cons_of_mem d hz)) (!c) (bitXor a (bitXor g₀ d))
        with ⟨q, hq⟩
      have hbit : xor (!c) ((if tl.length % 2 = 1 then true else false)) =
          xor c ((if (d :: tl).length % 2 = 1 then true else false)) := by
        simp only [List.length_cons]
        by_cases ho : tl.length % 2 = 1
        · have he : (tl.length + 1) % 2 ≠ 1 := by omega
          cases c <;> simp [ho, he]
        · have he : (tl.length + 1) % 2 = 1 := by omega
          cases c <;> simp [ho, he]
      have hvec : bitXor (bitXor a (bitXor g₀ d))
            (bitXor (if tl.length % 2 = 1 then g₀ else bitZero n)
              (tl.foldr bitXor (bitZero n))) =
          bitXor a (bitXor (if (d :: tl).length % 2 = 1 then g₀ else bitZero n)
            ((d :: tl).foldr bitXor (bitZero n))) := by
        simp only [List.length_cons, List.foldr]
        by_cases ho : tl.length % 2 = 1
        · have he : (tl.length + 1) % 2 ≠ 1 := by omega
          simp only [if_pos ho, if_neg he]
          funext i; dsimp [bitXor, bitZero]
          cases a i <;> cases g₀ i <;> cases d i <;> cases tl.foldr bitXor (bitZero n) i <;> rfl
        · have he : (tl.length + 1) % 2 = 1 := by omega
          simp only [if_neg ho, if_pos he]
          funext i; dsimp [bitXor, bitZero]
          cases a i <;> cases g₀ i <;> cases d i <;> cases tl.foldr bitXor (bitZero n) i <;> rfl
      have hend : (xor (!c) ((if tl.length % 2 = 1 then true else false)),
            bitXor (bitXor a (bitXor g₀ d))
              (bitXor (if tl.length % 2 = 1 then g₀ else bitZero n)
                (tl.foldr bitXor (bitZero n)))) =
          (xor c ((if (d :: tl).length % 2 = 1 then true else false)),
            bitXor a (bitXor (if (d :: tl).length % 2 = 1 then g₀ else bitZero n)
              ((d :: tl).foldr bitXor (bitZero n)))) := Prod.ext hbit hvec
      have hq' : ∃ q' : H.Walk (!c, bitXor a (bitXor g₀ d))
          (xor c ((if (d :: tl).length % 2 = 1 then true else false)),
            bitXor a (bitXor (if (d :: tl).length % 2 = 1 then g₀ else bitZero n)
              ((d :: tl).foldr bitXor (bitZero n)))), q'.length = tl.length := by
        rw [← hend]; exact ⟨q, hq⟩
      rcases hq' with ⟨q', hq'len⟩
      exact ⟨SimpleGraph.Walk.cons hadj q', by rw [SimpleGraph.Walk.length_cons, hq'len]; rfl⟩
  let r₀ : Bool × (Fin n → Bool) := (false, bitZero n)
  let r₁ : Bool × (Fin n → Bool) := (true, g₀)
  have hrr : H.Adj r₀ r₁ := ⟨by simp [r₀, r₁], by simpa [r₀, r₁, zero_bitXor] using hg₀⟩
  refine exists_bicentered_bfs_tree hrr fun ⟨b, x⟩ => ?_
  cases b
  · rcases hshort x with ⟨l, hlen, hmem, hsum⟩
    by_cases ho : l.length % 2 = 1
    · rcases hwalk l hmem true g₀ with ⟨p, hp⟩
      have hend : (xor true ((if l.length % 2 = 1 then true else false)),
          bitXor g₀ (bitXor (if l.length % 2 = 1 then g₀ else bitZero n)
            (l.foldr bitXor (bitZero n)))) = (false, x) := by
        simp [ho, hsum, bitXor_cancel_left]
      have hp' : ∃ q : H.Walk r₁ (false, x), q.length = l.length := by
        change ∃ q : H.Walk (true, g₀) (false, x), q.length = l.length
        rw [← hend]; exact ⟨p, hp⟩
      rcases hp' with ⟨q, hq⟩
      exact Or.inr ⟨q.reverse, by simp [hq, hlen]⟩
    · rcases hwalk l hmem false (bitZero n) with ⟨p, hp⟩
      have hend : (xor false ((if l.length % 2 = 1 then true else false)),
          bitXor (bitZero n) (bitXor (if l.length % 2 = 1 then g₀ else bitZero n)
            (l.foldr bitXor (bitZero n)))) = (false, x) := by
        simp [ho, hsum, zero_bitXor]
      have hp' : ∃ q : H.Walk r₀ (false, x), q.length = l.length := by
        change ∃ q : H.Walk (false, bitZero n) (false, x), q.length = l.length
        rw [← hend]; exact ⟨p, hp⟩
      rcases hp' with ⟨q, hq⟩
      exact Or.inl ⟨q.reverse, by simp [hq, hlen]⟩
  · rcases hshort (bitXor g₀ x) with ⟨l, hlen, hmem, hsum⟩
    by_cases ho : l.length % 2 = 1
    · rcases hwalk l hmem false (bitZero n) with ⟨p, hp⟩
      have hend : (xor false ((if l.length % 2 = 1 then true else false)),
          bitXor (bitZero n) (bitXor (if l.length % 2 = 1 then g₀ else bitZero n)
            (l.foldr bitXor (bitZero n)))) = (true, x) := by
        simp [ho, hsum, zero_bitXor, bitXor_cancel_left]
      have hp' : ∃ q : H.Walk r₀ (true, x), q.length = l.length := by
        change ∃ q : H.Walk (false, bitZero n) (true, x), q.length = l.length
        rw [← hend]; exact ⟨p, hp⟩
      rcases hp' with ⟨q, hq⟩
      exact Or.inl ⟨q.reverse, by simp [hq, hlen]⟩
    · rcases hwalk l hmem true g₀ with ⟨p, hp⟩
      have hend : (xor true ((if l.length % 2 = 1 then true else false)),
          bitXor g₀ (bitXor (if l.length % 2 = 1 then g₀ else bitZero n)
            (l.foldr bitXor (bitZero n)))) = (true, x) := by
        simp [ho, hsum, zero_bitXor, bitXor_cancel_left]
      have hp' : ∃ q : H.Walk r₁ (true, x), q.length = l.length := by
        change ∃ q : H.Walk (true, g₀) (true, x), q.length = l.length
        rw [← hend]; exact ⟨p, hp⟩
      rcases hp' with ⟨q, hq⟩
      exact Or.inr ⟨q.reverse, by simp [hq, hlen]⟩

private lemma tree_exists_center_radius {V : Type*} [Finite V] {S : SimpleGraph V}
    (hS : S.IsTree) {R : ℕ} (hdiam : HasDiameterAtMost S (2 * R)) :
    ∃ c : V, ∀ w : V, ∃ p : S.Walk c w, p.length ≤ R := by
  cases nonempty_fintype V
  classical
  let pairs : Finset (V × V) := Finset.univ
  have hne : pairs.Nonempty := let ⟨v₀⟩ := hS.connected.nonempty; ⟨(v₀, v₀), Finset.mem_univ _⟩
  let pdist : V × V → ℕ := fun ab =>
    (Classical.choose (hS.connected.preconnected ab.1 ab.2).exists_isPath).length
  have hpdist_spec : ∀ a b : V, ∃ p : S.Walk a b, p.IsPath ∧ p.length = pdist (a, b) := by
    intro a b
    let h := (hS.connected.preconnected a b).exists_isPath
    exact ⟨Classical.choose h, Classical.choose_spec h, rfl⟩
  have hpdist_eq : ∀ {a b : V} (p : S.Walk a b), p.IsPath → p.length = pdist (a, b) := by
    intro a b p hp
    rcases hpdist_spec a b with ⟨q, hq, hql⟩
    rw [tree_path_unique hS p q hp hq, hql]
  have hpdist_le_walk : ∀ {a b : V} (p : S.Walk a b), pdist (a, b) ≤ p.length := by
    intro a b p
    rw [← hpdist_eq p.bypass p.bypass_isPath]
    exact p.length_bypass_le_length
  rcases Finset.exists_max_image pairs pdist hne with ⟨⟨x, y⟩, _, hmax⟩
  rcases hpdist_spec x y with ⟨P, hP, hPlen⟩
  have hPle : P.length ≤ 2 * R := by
    rcases hdiam x y with ⟨q, hq⟩
    rw [hPlen]; exact (hpdist_le_walk q).trans hq
  let k : ℕ := P.length / 2
  have hk_le_P : k ≤ P.length := Nat.div_le_self _ _
  have hk_le_R : k ≤ R := by omega
  have split_walk : ∀ {a b : V} (q : S.Walk a b) (t : ℕ), t ≤ q.length →
      q.IsPath → ∃ (c : V) (q₁ : S.Walk a c) (q₂ : S.Walk c b),
        q₁.IsPath ∧ q₂.IsPath ∧ q₁.length = t ∧ q₂.length = q.length - t ∧
        q = q₁.append q₂ := by
    intro a b q
    induction q with
    | @nil a =>
      intro t ht _
      have ht0 : t = 0 := by simpa using ht
      subst ht0
      exact ⟨a, (SimpleGraph.Walk.nil : S.Walk a a), (SimpleGraph.Walk.nil : S.Walk a a),
        SimpleGraph.Walk.IsPath.nil, SimpleGraph.Walk.IsPath.nil, rfl, rfl, rfl⟩
    | @cons a m b ham rest ih =>
      intro t ht hqp
      cases t with
      | zero =>
        exact ⟨a, SimpleGraph.Walk.nil, SimpleGraph.Walk.cons ham rest,
          SimpleGraph.Walk.IsPath.nil, hqp, rfl, by simp, rfl⟩
      | succ t =>
        have ht' : t ≤ rest.length := by simp at ht; omega
        rcases ih t ht' hqp.of_cons with ⟨c, q₁, q₂, hq₁, hq₂, hl₁, hl₂, hreq⟩
        have ha_not : a ∉ q₁.support := by
          intro ha
          have hnd : (a :: rest.support).Nodup := by
            simpa [SimpleGraph.Walk.support_cons] using hqp.support_nodup
          have hsub : a ∈ rest.support := by
            rw [hreq]; exact (q₁.mem_support_append_iff q₂).2 (Or.inl ha)
          exact (List.nodup_cons.1 hnd).1 hsub
        exact ⟨c, SimpleGraph.Walk.cons ham q₁, q₂,
          (SimpleGraph.Walk.cons_isPath_iff ham q₁).2 ⟨hq₁, ha_not⟩, hq₂,
          by simp [hl₁], by simp [hl₂], by simp [hreq]⟩
  rcases split_walk P k hk_le_P hP with ⟨c, P₁, P₂, hP₁, hP₂, hP₁l, hP₂l, hPeq⟩
  refine ⟨c, fun w => ?_⟩
  rcases hpdist_spec c w with ⟨Q, hQ, _⟩
  refine ⟨Q, ?_⟩
  by_contra hgt
  have hQgt : R < Q.length := by omega
  have hP₂le : P₂.length ≤ R := by
    by_cases hev : P.length % 2 = 0
    · omega
    · omega
  cases Q with
  | nil => simp at hQgt
  | @cons c u w hcu Qrest =>
    have hcu_not_both : ¬ (u ∈ P₁.reverse.support ∧ u ∈ P₂.support) := by
      rintro ⟨h1, h2⟩
      have h1' : u ∈ P₁.support := List.mem_reverse.1 (P₁.support_reverse ▸ h1)
      have hnd : P.support.Nodup := hP.support_nodup
      rw [hPeq, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
      cases P₂ with
      | nil => exact S.ne_of_adj hcu (List.mem_singleton.1 h2).symm
      | @cons c z y hcz r2 =>
        rcases List.mem_cons.1 h2 with rfl | h2t
        · exact S.ne_of_adj hcu rfl
        · exact hnd.2.2 u h1' u h2t rfl
    have hjoin : ∀ {z : V} (A : S.Walk c z), A.IsPath → u ∉ A.support →
        A.length + (SimpleGraph.Walk.cons hcu Qrest).length ≤ P.length := by
      intro z A hAp hunot
      have hdisj : ∀ t : V, t ∈ A.support → t ∈ Qrest.support → False := by
        intro t htA htQ
        let w₁ : S.Walk c t := A.takeUntil t htA
        let w₂ : S.Walk c t := SimpleGraph.Walk.cons hcu (Qrest.takeUntil t htQ)
        have hw₁ : w₁.IsPath := hAp.takeUntil htA
        have hw₂ : w₂.IsPath := (SimpleGraph.Walk.cons_isPath_iff hcu _).2
          ⟨hQ.of_cons.takeUntil htQ, fun hc => by
            have hnd := hQ.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Qrest.support_takeUntil_subset_support htQ hc)⟩
        have heq := tree_path_unique hS w₁ w₂ hw₁ hw₂
        have huw₂ : u ∈ w₂.support := by simp [w₂, SimpleGraph.Walk.support_cons]
        rw [← heq] at huw₂
        exact hunot (A.support_takeUntil_subset_support htA huw₂)
      let W : S.Walk z w := A.reverse.append (SimpleGraph.Walk.cons hcu Qrest)
      have hWsup : W.support = A.support.reverse ++ Qrest.support := by
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse]
        rfl
      have hWnd : W.support.Nodup := by
        rw [hWsup, List.nodup_append]
        exact ⟨List.nodup_reverse.2 hAp.support_nodup, hQ.of_cons.support_nodup,
          fun a ha b hb hab => by subst hab; exact hdisj a (List.mem_reverse.1 ha) hb⟩
      have hWp : W.IsPath := SimpleGraph.Walk.IsPath.mk' hWnd
      have hle : pdist (z, w) ≤ pdist (x, y) := hmax (z, w) (Finset.mem_univ _)
      rw [← hpdist_eq W hWp, ← hPlen] at hle
      simpa [W] using hle
    by_cases hu1 : u ∈ P₁.reverse.support
    · have hu2 : u ∉ P₂.support := fun h => hcu_not_both ⟨hu1, h⟩
      have hle := hjoin P₂ hP₂ hu2
      have hQlen : (SimpleGraph.Walk.cons hcu Qrest).length = Qrest.length + 1 := rfl
      simp only [SimpleGraph.Walk.length_cons] at hQgt hle
      omega
    · have hP₁r : P₁.reverse.IsPath := hP₁.reverse
      have hle := hjoin P₁.reverse hP₁r hu1
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hQgt hle
      omega

/-- **Exact sharpness of the `2 * n + 1` bipartite Cayley spanning-tree diameter bound**: for every
`n ≥ 1`, the standard affine-basis subset `standardAffineBasis n` of `Fin n → Bool` is nonempty
and its difference set generates `Fin n → Bool` under XOR, yet no spanning tree of
`bipCayleyGraph n (standardAffineBasis n)` has diameter at most `2 * n`. -/
theorem bipCayley_diameter_sharp (n : ℕ) (hn : 1 ≤ n) :
    (standardAffineBasis n).Nonempty ∧
    (∀ d : Fin n → Bool, XorSpan (xorDiffSet (standardAffineBasis n)) d) ∧
    ∀ S : SimpleGraph (Bool × (Fin n → Bool)),
      IsSpanningTree (bipCayleyGraph n (standardAffineBasis n)) S →
      ¬ HasDiameterAtMost S (2 * n) := by
  have _ := hn
  let I := standardAffineBasis n
  have h0I : bitZero n ∈ I := Or.inl rfl
  have hsingleI : ∀ i : Fin n, bitSingle i ∈ I := fun i => Or.inr ⟨i, rfl⟩
  have hgen : ∀ d : Fin n → Bool, XorSpan (xorDiffSet I) d := by
    intro d
    let A : Finset (Fin n → Bool) :=
      (Finset.univ.filter fun i : Fin n => d i = true).image bitSingle
    have hAsum : finsetBitXor A = d := by
      classical
      funext j
      have hsub : ∀ F : Finset (Fin n),
          finsetBitXor (F.image bitSingle) j = (if j ∈ F then true else false) := by
        intro F
        induction F using Finset.induction_on with
        | empty => simp [finsetBitXor_empty, bitZero]
        | @insert a F ha ih =>
          have hnot : bitSingle a ∉ F.image bitSingle := by
            intro hm
            rcases Finset.mem_image.1 hm with ⟨b, hb, hab⟩
            have h1 := congrFun hab a
            have hba : b = a := by
              by_contra hne; simp [bitSingle, (Ne.symm hne)] at h1
            exact ha (hba ▸ hb)
          rw [Finset.image_insert, finsetBitXor_insert hnot]
          dsimp [bitXor]; rw [ih]
          by_cases hja : j = a
          · subst hja; simp [bitSingle, ha]
          · simp [bitSingle, hja]
      rw [hsub]; simp
    rw [← hAsum]
    refine finsetBitXor_mem_xorSpan A fun x hx => ?_
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact ⟨bitSingle i, hsingleI i, bitZero n, h0I, (bitXor_zero _).symm⟩
  refine ⟨⟨bitZero n, h0I⟩, hgen, fun S hS hdiam => ?_⟩
  rcases tree_exists_center_radius hS.2 hdiam with ⟨⟨cb, cx⟩, hrad⟩
  let H := bipCayleyGraph n I
  let wt : (Fin n → Bool) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i = true).card
  have hwt_step : ∀ {a b : Fin n → Bool}, bitXor a b ∈ I →
    wt (bitXor cx b) ≤ wt (bitXor cx a) + 1 := by
    intro a b hab
    rcases hab with h0 | ⟨i₀, hi₀⟩
    · have hab_eq : a = b := by
        have := congrArg (bitXor a) h0
        have h2 : bitXor a (bitZero n) = bitXor a (bitXor a b) := this.symm
        rwa [bitXor_zero, bitXor_cancel_left] at h2
      subst hab_eq; omega
    · have hsub : (Finset.univ.filter fun j : Fin n => bitXor cx b j = true) ⊆
          insert i₀ (Finset.univ.filter fun j : Fin n => bitXor cx a j = true) := by
        intro j hj
        by_cases hji : j = i₀
        · rw [hji]; exact Finset.mem_insert_self i₀ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩)
          have h1 := congrFun hi₀ j
          simp only [bitSingle, if_neg hji] at h1
          have habj : a j = b j := by
            dsimp [bitXor] at h1; revert h1; cases a j <;> cases b j <;> simp
          have h2 := (Finset.mem_filter.1 hj).2
          simpa [bitXor, habj] using h2
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hwalk_inv : ∀ {p q : Bool × (Fin n → Bool)} (w : H.Walk p q),
      wt (bitXor cx q.2) ≤ wt (bitXor cx p.2) + w.length ∧
      q.1 = xor p.1 ((if w.length % 2 = 1 then true else false)) := by
    intro p q w
    induction w with
    | nil => simp
    | @cons p m q hpm rest ih =>
      have hs := hwt_step hpm.2
      have hpm1 : m.1 = !p.1 := by
        have hne1 := hpm.1; revert hne1; cases p.1 <;> cases m.1 <;> simp
      refine ⟨by simp only [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      rw [ih.2, hpm1, SimpleGraph.Walk.length_cons]
      by_cases ho : rest.length % 2 = 1
      · have he : (rest.length + 1) % 2 ≠ 1 := by omega
        cases p.1 <;> simp [ho, he]
      · have he : (rest.length + 1) % 2 = 1 := by omega
        cases p.1 <;> simp [ho, he]
  let anti_b : Bool := xor cb ((if (n + 1) % 2 = 1 then true else false))
  let anti_x : Fin n → Bool := fun i => !(cx i)
  rcases hrad (anti_b, anti_x) with ⟨pS, hpS⟩
  let pH : H.Walk (cb, cx) (anti_b, anti_x) := pS.map (SimpleGraph.Hom.ofLE hS.1)
  have hpHlen : pH.length = pS.length := SimpleGraph.Walk.length_map _ _
  rcases hwalk_inv pH with ⟨hwt_le, hpar⟩
  have hwt0 : wt (bitXor cx cx) = 0 := by simp [wt, bitXor_self, bitZero]
  have hwt1 : wt (bitXor cx anti_x) = n := by
    have hall : (Finset.univ.filter fun i : Fin n => bitXor cx anti_x i = true) = Finset.univ := by
      ext i; simp [anti_x, bitXor]
    simp [wt, hall]
  rw [hwt0, hwt1, hpHlen] at hwt_le
  have hlen_eq : pS.length = n := by omega
  rw [hpHlen, hlen_eq] at hpar
  dsimp [anti_b] at hpar
  by_cases ho : n % 2 = 1
  · have he : (n + 1) % 2 ≠ 1 := by omega
    cases cb <;> simp [ho, he] at hpar
  · have he : (n + 1) % 2 = 1 := by omega
    cases cb <;> simp [ho, he] at hpar

/-! ## Section 4: The XOR-translation dual-cube lift and solution of Conjecture 1 -/

private def dualCubeIso (n : ℕ) :
    cayleyClusterDual (Fin n → Bool) (hypercube n) ≃g dualCube (n + 1) :=
  let toF : Bool × (Fin n → Bool) × (Fin n → Bool) → (Fin (2 * (n + 1) - 1) → Bool) :=
    fun ⟨c, a, b⟩ p =>
      if h1 : p.1 < n then b ⟨p.1, h1⟩
      else if h2 : p.1 < 2 * n then a ⟨p.1 - n, by omega⟩
      else c
  let invF : (Fin (2 * (n + 1) - 1) → Bool) → Bool × (Fin n → Bool) × (Fin n → Bool) :=
    fun u =>
      (u ⟨2 * n, by omega⟩,
       fun i => u ⟨n + i.1, by omega⟩,
       fun i => u ⟨i.1, by omega⟩)
  { toFun := toF
    invFun := invF
    left_inv := fun ⟨c, a, b⟩ => by
      have hc : toF (c, a, b) ⟨2 * n, by omega⟩ = c := by
        dsimp [toF]; rw [dif_neg (by omega), dif_neg (by omega)]
      have ha : (fun i : Fin n => toF (c, a, b) ⟨n + i.1, by omega⟩) = a := by
        funext i; dsimp [toF]
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hb : (fun i : Fin n => toF (c, a, b) ⟨i.1, by omega⟩) = b := by
        funext i; simp [toF, i.2]
      exact Prod.ext (by simpa [invF] using hc) (Prod.ext ha hb)
    right_inv := fun u => by
      funext p; dsimp [toF, invF]
      by_cases h1 : p.1 < n
      · rw [dif_pos h1]
      · rw [dif_neg h1]
        by_cases h2 : p.1 < 2 * n
        · rw [dif_pos h2]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dif_neg h2]; congr 1; exact Fin.ext (by have := p.2; dsimp at *; omega)
    map_rel_iff' := by
      intro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩
      have htop : ∀ q : Fin (2 * (n + 1) - 1), q.1 + 1 = 2 * (n + 1) - 1 ↔ q.1 = 2 * n := by
        intro q; have := q.2; omega
      have htop_val : ∀ (c : Bool) (a b : Fin n → Bool) (q : Fin (2 * (n + 1) - 1)),
          q.1 = 2 * n → toF (c, a, b) q = c := by
        intro c a b q hq; dsimp [toF]; rw [dif_neg (by omega), dif_neg (by omega)]
      constructor
      · rintro ⟨p, hp, hq, hcase⟩
        rcases hcase with ⟨hlow, hcl⟩ | ⟨hmid1, hmid2, hcl⟩ | hcross
        · have hpn : p.1 < n := by omega
          rcases hcl ⟨2 * n, by omega⟩ (by dsimp; omega) with ⟨hc1, hc2⟩
          rw [Equiv.coe_fn_mk, htop_val c₁ a₁ b₁ _ rfl] at hc1
          rw [Equiv.coe_fn_mk, htop_val c₂ a₂ b₂ _ rfl] at hc2
          left
          refine ⟨hc1, hc2, funext fun i => ?_, ⟨⟨p.1, hpn⟩, ?_, fun j hj => ?_⟩⟩
          · have h := hq ⟨n + i.1, by omega⟩ (fun e => by
              have := congrArg Fin.val e; dsimp at this; omega)
            dsimp [toF] at h
            rw [dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_pos (by omega)] at h
            have hi : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            simpa [hi] using h
          · simpa [toF, hpn] using hp
          · have h := hq ⟨j.1, by omega⟩
              (fun e => hj (Fin.ext (by have := congrArg Fin.val e; dsimp at this ⊢; omega)))
            simpa [toF, j.2] using h
        · have hge : n ≤ p.1 := by omega
          have hlt : p.1 < 2 * n := by omega
          rcases hcl ⟨2 * n, by omega⟩ (by dsimp; omega) with ⟨hc1, hc2⟩
          rw [Equiv.coe_fn_mk, htop_val c₁ a₁ b₁ _ rfl] at hc1
          rw [Equiv.coe_fn_mk, htop_val c₂ a₂ b₂ _ rfl] at hc2
          right; left
          refine ⟨hc1, hc2, funext fun i => ?_, ⟨⟨p.1 - n, by omega⟩, ?_, fun j hj => ?_⟩⟩
          · have h := hq ⟨i.1, by omega⟩ (fun e => by
              have := congrArg Fin.val e; dsimp at this; omega)
            simpa [toF, i.2] using h
          · change toF (c₁, a₁, b₁) p ≠ toF (c₂, a₂, b₂) p at hp
            dsimp only [toF] at hp
            rwa [dif_neg (by omega), dif_pos hlt, dif_neg (by omega), dif_pos hlt] at hp
          · have h := hq ⟨n + j.1, by omega⟩
              (fun e => hj (Fin.ext (by have := congrArg Fin.val e; dsimp at this ⊢; omega)))
            dsimp [toF] at h
            rw [dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_pos (by omega)] at h
            have hj' : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            simpa [hj'] using h
        · have hp2 : p.1 = 2 * n := (htop p).1 hcross
          right; right
          change toF (c₁, a₁, b₁) p ≠ toF (c₂, a₂, b₂) p at hp
          rw [htop_val c₁ a₁ b₁ p hp2, htop_val c₂ a₂ b₂ p hp2] at hp
          refine ⟨hp, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
          · have h := hq ⟨n + i.1, by omega⟩ (fun e => by
              have := congrArg Fin.val e; dsimp at this; omega)
            dsimp [toF] at h
            rw [dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_pos (by omega)] at h
            have hi : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            simpa [hi] using h
          · have h := hq ⟨i.1, by omega⟩ (fun e => by
              have := congrArg Fin.val e; dsimp at this; omega)
            simpa [toF, i.2] using h
      · rintro (⟨rfl, rfl, rfl, ⟨i, hi, hj⟩⟩ | ⟨rfl, rfl, rfl, ⟨i, hi, hj⟩⟩ | ⟨hc, hab⟩)
        · refine ⟨⟨i.1, by omega⟩, by simpa [toF, i.2] using hi, fun q hq => ?_,
            Or.inl ⟨by dsimp; omega, fun q hq0 => ?_⟩⟩
          · dsimp [toF]
            by_cases h1 : q.1 < n
            · rw [dif_pos h1, dif_pos h1]
              exact hj ⟨q.1, h1⟩ (fun e => hq (Fin.ext (by
                have : q.1 = i.1 := congrArg Fin.val e; dsimp; omega)))
            · rw [dif_neg h1, dif_neg h1]
          · have hq2 := (htop q).1 hq0
            exact ⟨htop_val false a₁ b₁ q hq2, htop_val false a₁ b₂ q hq2⟩
        · refine ⟨⟨n + i.1, by omega⟩, ?_, fun q hq => ?_,
            Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, fun q hq0 => ?_⟩)⟩
          · dsimp [toF]
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hi' : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            simpa [hi'] using hi
          · dsimp [toF]
            by_cases h1 : q.1 < n
            · rw [dif_pos h1, dif_pos h1]
            · rw [dif_neg h1, dif_neg h1]
              by_cases h2 : q.1 < 2 * n
              · rw [dif_pos h2, dif_pos h2]
                exact hj ⟨q.1 - n, by omega⟩
                  (fun e => hq (Fin.ext (by
                    have : q.1 - n = i.1 := congrArg Fin.val e; dsimp; omega)))
              · rw [dif_neg h2, dif_neg h2]
          · have hq2 := (htop q).1 hq0
            exact ⟨htop_val true a₁ b₁ q hq2, htop_val true a₂ b₁ q hq2⟩
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          refine ⟨⟨2 * n, by omega⟩, ?_, fun q hq => ?_, Or.inr (Or.inr (by dsimp; omega))⟩
          · exact fun h => hc (by
              have h' : toF (c₁, a₁, b₁) ⟨2 * n, by omega⟩ =
                  toF (c₂, a₁, b₁) ⟨2 * n, by omega⟩ := h
              rwa [htop_val c₁ a₁ b₁ _ rfl, htop_val c₂ a₁ b₁ _ rfl] at h')
          · have hlt : q.1 < 2 * n := by
              have := q.2
              by_contra hge
              exact hq (Fin.ext (by dsimp; omega))
            dsimp [toF]
            by_cases h1 : q.1 < n
            · rw [dif_pos h1, dif_pos h1]
            · rw [dif_neg h1, dif_neg h1, dif_pos hlt, dif_pos hlt] }

private def bipInternalGraph {A : Type*} [Sub A] (T : SimpleGraph A) :
    SimpleGraph (Bool × A) where
  Adj p q := p.1 ≠ q.1 ∧ IsInternalVertex T (if p.1 = false then q.2 - p.2 else p.2 - q.2)
  symm := ⟨fun p q ⟨hc, hi⟩ =>
    ⟨hc.symm, by
      rcases p with ⟨cp, xp⟩; rcases q with ⟨cq, xq⟩
      cases cp <;> cases cq
      · exact (hc rfl).elim
      · simpa using hi
      · simpa using hi
      · exact (hc rfl).elim⟩⟩
  loopless := ⟨fun _ ⟨hc, _⟩ => hc rfl⟩

private def dualLiftTree {A : Type*} [AddCommGroup A]
    (T : SimpleGraph A) (S : SimpleGraph (Bool × A)) : SimpleGraph (Bool × A × A) where
  Adj p q :=
    (p.1 = false ∧ q.1 = false ∧ p.2.1 = q.2.1 ∧ T.Adj (p.2.2 - p.2.1) (q.2.2 - q.2.1)) ∨
    (p.1 = true ∧ q.1 = true ∧ p.2.2 = q.2.2 ∧ T.Adj (p.2.2 - p.2.1) (q.2.2 - q.2.1)) ∨
    (p.1 ≠ q.1 ∧ p.2 = q.2 ∧
      S.Adj (p.1, if p.1 = false then p.2.1 else p.2.2)
            (q.1, if q.1 = false then q.2.1 else q.2.2))
  symm := ⟨fun _ _ h =>
    h.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩)
      (fun h' => h'.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, h4.symm⟩)
        (fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩))⟩
  loopless := ⟨fun _ h =>
    h.elim (fun ⟨_, _, _, h4⟩ => T.ne_of_adj h4 rfl)
      (fun h' => h'.elim (fun ⟨_, _, _, h4⟩ => T.ne_of_adj h4 rfl) (fun ⟨h1, _, _⟩ => h1 rfl))⟩

private def clusterProj {A : Type*} (p : Bool × A × A) : Bool × A :=
  (p.1, if p.1 = false then p.2.1 else p.2.2)

private lemma dualLiftTree_properties {A : Type*} [AddCommGroup A] {G T : SimpleGraph A}
    (htrans : IsTranslationInvariant G) (hT : IsSpanningTree G T)
    {S : SimpleGraph (Bool × A)}
    (hS : IsSpanningTree (bipInternalGraph T) S) :
    let T' := dualLiftTree T S
    IsSpanningTree (cayleyClusterDual A G) T' ∧
    (∀ p : Bool × A × A, IsInternalVertex T' p ↔ IsInternalVertex T (p.2.2 - p.2.1)) ∧
    (∀ DT DS : ℕ, HasDiameterAtMost T DT → HasDiameterAtMost S DS →
      HasDiameterAtMost T' ((DS + 1) * DT + DS)) := by
  let T' := dualLiftTree T S
  have hle : T' ≤ cayleyClusterDual A G := by
    intro p q h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, _⟩
    · left; refine ⟨h1, h2, h3, ?_⟩
      have hg := hT.1 h4
      rw [h3] at hg
      have := (htrans q.2.1 (p.2.2 - q.2.1) (q.2.2 - q.2.1)).2 hg
      simpa [sub_add_cancel] using this
    · right; left; refine ⟨h1, h2, h3, ?_⟩
      have hg := hT.1 h4
      rw [h3] at hg
      have htr := (htrans (p.2.1 + q.2.1 - q.2.2) (q.2.2 - p.2.1) (q.2.2 - q.2.1)).2 hg
      have eq1 : q.2.2 - p.2.1 + (p.2.1 + q.2.1 - q.2.2) = q.2.1 := by
        rw [add_sub_assoc, ← add_assoc, sub_add_cancel, add_sub_cancel]
      have eq2 : q.2.2 - q.2.1 + (p.2.1 + q.2.1 - q.2.2) = p.2.1 := by
        rw [add_comm p.2.1 q.2.1, add_sub_assoc, ← add_assoc, sub_add_cancel,
          add_sub_cancel]
      rw [eq1, eq2] at htr
      exact htr.symm
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hint : ∀ p : Bool × A × A, IsInternalVertex T' p ↔
      IsInternalVertex T (p.2.2 - p.2.1) := by
    rintro ⟨c, a, b⟩
    cases c
    · constructor
      · rintro ⟨q₁, q₂, hq, h1, h2⟩
        have hcase : ∀ {q : Bool × A × A}, T'.Adj (false, a, b) q →
            (q.1 = false ∧ q.2.1 = a ∧ T.Adj (b - a) (q.2.2 - a)) ∨
            IsInternalVertex T (b - a) := by
          intro q h
          rcases h with ⟨_, hq1, hqa, ht⟩ | ⟨hf, _, _, _⟩ | ⟨hc, heq, hs⟩
          · exact Or.inl ⟨hq1, hqa.symm, by simpa [hqa.symm] using ht⟩
          · cases hf
          · rcases hS.1 hs with ⟨_, hi⟩
            have hq1 : q.1 = true := by revert hc; cases q.1 <;> simp
            have hab : q.2 = (a, b) := heq.symm
            exact Or.inr (by simpa [hq1, hab] using hi)
        rcases hcase h1 with ⟨c1, a1, t1⟩ | hi
        · rcases hcase h2 with ⟨c2, a2, t2⟩ | hi
          · refine ⟨q₁.2.2 - a, q₂.2.2 - a, fun he => hq ?_, t1, t2⟩
            rcases q₁ with ⟨_, _, z₁⟩; rcases q₂ with ⟨_, _, z₂⟩
            dsimp at c1 a1 c2 a2 he
            subst c1 a1 c2 a2
            exact Prod.ext rfl (Prod.ext rfl (sub_left_inj.1 he))
          · exact hi
        · exact hi
      · rintro ⟨u₁, u₂, hu, ht₁, ht₂⟩
        refine ⟨(false, a, u₁ + a), (false, a, u₂ + a),
          fun h => hu (add_right_cancel (Prod.mk.inj (Prod.mk.inj h).2).2),
          Or.inl ⟨rfl, rfl, rfl, by simpa [add_sub_cancel_right] using ht₁⟩,
          Or.inl ⟨rfl, rfl, rfl, by simpa [add_sub_cancel_right] using ht₂⟩⟩
    · constructor
      · rintro ⟨q₁, q₂, hq, h1, h2⟩
        have hcase : ∀ {q : Bool × A × A}, T'.Adj (true, a, b) q →
            (q.1 = true ∧ q.2.2 = b ∧ T.Adj (b - a) (b - q.2.1)) ∨
            IsInternalVertex T (b - a) := by
          intro q h
          rcases h with ⟨hf, _, _, _⟩ | ⟨_, hq1, hqb, ht⟩ | ⟨hc, heq, hs⟩
          · cases hf
          · exact Or.inl ⟨hq1, hqb.symm, by simpa [hqb.symm] using ht⟩
          · rcases hS.1 hs with ⟨_, hi⟩
            have hq1 : q.1 = false := by revert hc; cases q.1 <;> simp
            have hab : q.2 = (a, b) := heq.symm
            exact Or.inr (by simpa [hq1, hab] using hi)
        rcases hcase h1 with ⟨c1, b1, t1⟩ | hi
        · rcases hcase h2 with ⟨c2, b2, t2⟩ | hi
          · refine ⟨b - q₁.2.1, b - q₂.2.1, fun he => hq ?_, t1, t2⟩
            rcases q₁ with ⟨_, z₁, _⟩; rcases q₂ with ⟨_, z₂, _⟩
            dsimp at c1 b1 c2 b2 he
            subst c1 b1 c2 b2
            exact Prod.ext rfl (Prod.ext (sub_right_inj.1 he) rfl)
          · exact hi
        · exact hi
      · rintro ⟨u₁, u₂, hu, ht₁, ht₂⟩
        refine ⟨(true, b - u₁, b), (true, b - u₂, b),
          fun h => hu (sub_right_inj.1 (Prod.mk.inj (Prod.mk.inj h).2).1),
          Or.inr (Or.inl ⟨rfl, rfl, rfl, by simpa [sub_sub_cancel] using ht₁⟩),
          Or.inr (Or.inl ⟨rfl, rfl, rfl, by simpa [sub_sub_cancel] using ht₂⟩)⟩
  have hfiber0 : ∀ (a : A) {u v : A} (w : T.Walk u v),
      ∃ w' : T'.Walk (false, a, u + a) (false, a, v + a), w'.length = w.length := by
    intro a u v w
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u m v hum _ ih =>
      rcases ih with ⟨w', hw'⟩
      have hadj : T'.Adj (false, a, u + a) (false, a, m + a) :=
        Or.inl ⟨rfl, rfl, rfl, by simpa [add_sub_cancel_right] using hum⟩
      exact ⟨SimpleGraph.Walk.cons hadj w', by simp [hw']⟩
  have hfiber1 : ∀ (b : A) {u v : A} (w : T.Walk u v),
      ∃ w' : T'.Walk (true, b - u, b) (true, b - v, b), w'.length = w.length := by
    intro b u v w
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u m v hum _ ih =>
      rcases ih with ⟨w', hw'⟩
      have hadj : T'.Adj (true, b - u, b) (true, b - m, b) :=
        Or.inr (Or.inl ⟨rfl, rfl, rfl, by simpa [sub_sub_cancel] using hum⟩)
      exact ⟨SimpleGraph.Walk.cons hadj w', by simp [hw']⟩
  have hsame_cluster : ∀ {p q : Bool × A × A}, clusterProj p = clusterProj q →
      (∃ w : T.Walk (p.2.2 - p.2.1) (q.2.2 - q.2.1),
        ∃ w' : T'.Walk p q, w'.length = w.length) ∧
      (∀ DT : ℕ, HasDiameterAtMost T DT → ∃ w' : T'.Walk p q, w'.length ≤ DT) := by
    rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ hcp
    have hc : c₁ = c₂ := (Prod.mk.inj hcp).1
    subst hc
    cases c₁
    · have ha : a₁ = a₂ := by simpa [clusterProj] using (Prod.mk.inj hcp).2
      subst ha
      constructor
      · rcases hT.2.connected.preconnected (b₁ - a₁) (b₂ - a₁) with ⟨w⟩
        rcases hfiber0 a₁ w with ⟨w', hw'⟩
        refine ⟨w, ?_⟩
        have hex : ∀ {x y : A}, (∃ q : T'.Walk (false, a₁, x) (false, a₁, y),
            q.length = w.length) → x = b₁ → y = b₂ →
            ∃ q : T'.Walk (false, a₁, b₁) (false, a₁, b₂), q.length = w.length := by
          rintro _ _ h rfl rfl; exact h
        exact hex ⟨w', hw'⟩ (sub_add_cancel b₁ a₁) (sub_add_cancel b₂ a₁)
      · intro DT hDT
        rcases hDT (b₁ - a₁) (b₂ - a₁) with ⟨w, hw⟩
        rcases hfiber0 a₁ w with ⟨w', hw'⟩
        exact (sub_add_cancel b₁ a₁) ▸ (sub_add_cancel b₂ a₁) ▸ ⟨w', hw'.symm ▸ hw⟩
    · have hb : b₁ = b₂ := by simpa [clusterProj] using (Prod.mk.inj hcp).2
      subst hb
      constructor
      · rcases hT.2.connected.preconnected (b₁ - a₁) (b₁ - a₂) with ⟨w⟩
        rcases hfiber1 b₁ w with ⟨w', hw'⟩
        refine ⟨w, ?_⟩
        have hex : ∀ {x y : A}, (∃ q : T'.Walk (true, x, b₁) (true, y, b₁),
            q.length = w.length) → x = a₁ → y = a₂ →
            ∃ q : T'.Walk (true, a₁, b₁) (true, a₂, b₁), q.length = w.length := by
          rintro _ _ h rfl rfl; exact h
        exact hex ⟨w', hw'⟩ (sub_sub_cancel b₁ a₁) (sub_sub_cancel b₁ a₂)
      · intro DT hDT
        rcases hDT (b₁ - a₁) (b₁ - a₂) with ⟨w, hw⟩
        rcases hfiber1 b₁ w with ⟨w', hw'⟩
        exact (sub_sub_cancel b₁ a₁) ▸ (sub_sub_cancel b₁ a₂) ▸ ⟨w', hw'.symm ▸ hw⟩
  have hcross_edge : ∀ {k₁ k₂ : Bool × A}, S.Adj k₁ k₂ →
      ∃ p₁ p₂ : Bool × A × A, clusterProj p₁ = k₁ ∧ clusterProj p₂ = k₂ ∧ T'.Adj p₁ p₂ := by
    rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hsk
    have hc : c₁ ≠ c₂ := (hS.1 hsk).1
    cases c₁ <;> cases c₂
    · exact (hc rfl).elim
    · exact ⟨(false, x₁, x₂), (true, x₁, x₂), rfl, rfl,
        Or.inr (Or.inr ⟨by simp, rfl, by simpa using hsk⟩)⟩
    · exact ⟨(true, x₂, x₁), (false, x₂, x₁), rfl, rfl,
        Or.inr (Or.inr ⟨by simp, rfl, by simpa using hsk⟩)⟩
    · exact (hc rfl).elim
  have hwalk_lift : ∀ {k₁ k₂ : Bool × A} (wS : S.Walk k₁ k₂)
      (p q : Bool × A × A), clusterProj p = k₁ → clusterProj q = k₂ →
      T'.Reachable p q ∧
      (∀ DT : ℕ, HasDiameterAtMost T DT →
        ∃ w' : T'.Walk p q, w'.length ≤ (wS.length + 1) * DT + wS.length) := by
    intro k₁ k₂ wS
    induction wS with
    | nil =>
      intro p q hp hq
      have hpq : clusterProj p = clusterProj q := hp.trans hq.symm
      refine ⟨let ⟨_, w', _⟩ := (hsame_cluster hpq).1; ⟨w'⟩, fun DT hDT => ?_⟩
      rcases (hsame_cluster hpq).2 DT hDT with ⟨w', hw'⟩
      exact ⟨w', by simpa using hw'⟩
    | @cons k₁ km k₂ hkm rest ih =>
      intro p q hp hq
      rcases hcross_edge hkm with ⟨p₁, p₂, hp₁, hp₂, hadj⟩
      have hpp₁ : clusterProj p = clusterProj p₁ := hp.trans hp₁.symm
      rcases ih p₂ q hp₂ hq with ⟨hreach2, hlen2⟩
      have hreach1 : T'.Reachable p p₁ := by
        rcases (hsame_cluster hpp₁).1 with ⟨_, w', _⟩; exact ⟨w'⟩
      refine ⟨hreach1.trans ((SimpleGraph.Adj.reachable hadj).trans hreach2), fun DT hDT => ?_⟩
      rcases (hsame_cluster hpp₁).2 DT hDT with ⟨w₁, hw₁⟩
      rcases hlen2 DT hDT with ⟨w₂, hw₂⟩
      refine ⟨w₁.append (SimpleGraph.Walk.cons hadj w₂), ?_⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      have hcalc : (rest.length + 1 + 1) * DT = DT + (rest.length + 1) * DT := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hcalc]; omega
  have hdiam_lift : ∀ DT DS : ℕ, HasDiameterAtMost T DT → HasDiameterAtMost S DS →
      HasDiameterAtMost T' ((DS + 1) * DT + DS) := by
    intro DT DS hDT hDS p q
    rcases hDS (clusterProj p) (clusterProj q) with ⟨wS, hwS⟩
    rcases (hwalk_lift wS p q rfl rfl).2 DT hDT with ⟨w', hw'⟩
    have hmul : (wS.length + 1) * DT ≤ (DS + 1) * DT :=
      Nat.mul_le_mul_right DT (Nat.add_le_add_right hwS 1)
    exact ⟨w', by omega⟩
  have hconn : T'.Connected :=
    { preconnected := fun p q => by
        rcases hS.2.connected.preconnected (clusterProj p) (clusterProj q) with ⟨wS⟩
        exact (hwalk_lift wS p q rfl rfl).1
      nonempty := let ⟨a₀⟩ := hT.2.connected.nonempty; ⟨(false, a₀, a₀)⟩ }
  have hacyc : T'.IsAcyclic := by
    intro v p hcyc
    have cross_inj : ∀ {a₁ b₁ a₂ b₂ : Bool × A × A},
        T'.Adj a₁ b₁ → a₁.1 ≠ b₁.1 → T'.Adj a₂ b₂ → a₂.1 ≠ b₂.1 →
        s(clusterProj a₁, clusterProj b₁) = s(clusterProj a₂, clusterProj b₂) →
        s(a₁, b₁) = s(a₂, b₂) := by
      intro a₁ b₁ a₂ b₂ h₁ hc₁ h₂ hc₂ heq
      have he1 : a₁.2 = b₁.2 := by
        rcases h₁ with ⟨f1, f2, _, _⟩ | ⟨f1, f2, _, _⟩ | ⟨_, h, _⟩
        · exact (hc₁ (f1.trans f2.symm)).elim
        · exact (hc₁ (f1.trans f2.symm)).elim
        · exact h
      have he2 : a₂.2 = b₂.2 := by
        rcases h₂ with ⟨f1, f2, _, _⟩ | ⟨f1, f2, _, _⟩ | ⟨_, h, _⟩
        · exact (hc₂ (f1.trans f2.symm)).elim
        · exact (hc₂ (f1.trans f2.symm)).elim
        · exact h
      have mk_eq : ∀ {p₁ q₁ r₁ t₁ : Bool × A × A}, p₁.1 ≠ q₁.1 → p₁.2 = q₁.2 →
          r₁.1 ≠ t₁.1 → r₁.2 = t₁.2 → clusterProj p₁ = clusterProj r₁ →
          clusterProj q₁ = clusterProj t₁ → p₁ = r₁ ∧ q₁ = t₁ := by
        rintro ⟨cp, ap, bp⟩ ⟨cq, aq, bq⟩ ⟨cr, ar, br⟩ ⟨ct, _, _⟩ hcpq hpq hcrt hrt g1 g2
        rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hrt with ⟨rfl, rfl⟩
        have hc1' : cp = cr := (Prod.mk.inj g1).1
        have hc2' : cq = ct := (Prod.mk.inj g2).1
        subst hc1' hc2'
        cases cp <;> cases cq
        · exact (hcpq rfl).elim
        · have ha : ap = ar := by simpa [clusterProj] using (Prod.mk.inj g1).2
          have hb : bp = br := by simpa [clusterProj] using (Prod.mk.inj g2).2
          subst ha hb; exact ⟨rfl, rfl⟩
        · have hb : bp = br := by simpa [clusterProj] using (Prod.mk.inj g1).2
          have ha : ap = ar := by simpa [clusterProj] using (Prod.mk.inj g2).2
          subst ha hb; exact ⟨rfl, rfl⟩
        · exact (hcpq rfl).elim
      rcases Sym2.eq_iff.1 heq with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · rcases mk_eq hc₁ he1 hc₂ he2 g1 g2 with ⟨rfl, rfl⟩; rfl
      · rcases mk_eq hc₁ he1 hc₂.symm he2.symm g1 g2 with ⟨rfl, rfl⟩; exact Sym2.eq_swap
    have projClean : ∀ {x y : Bool × A × A} (w : T'.Walk x y), w.edges.Nodup →
        ∃ wS : S.Walk (clusterProj x) (clusterProj y),
          wS.edges.Nodup ∧
          (∀ e ∈ wS.edges, ∃ p₁ p₂ : Bool × A × A,
            s(p₁, p₂) ∈ w.edges ∧ T'.Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧
            e = s(clusterProj p₁, clusterProj p₂)) ∧
          (wS.length = 0 → ∀ z ∈ w.support, clusterProj z = clusterProj x) := by
      intro x y w hnd
      induction w with
      | nil =>
        exact ⟨SimpleGraph.Walk.nil, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
          fun _ z hz => by rw [List.mem_singleton.1 hz]⟩
      | @cons x m y hxm rest ih =>
        rcases List.nodup_cons.1 hnd with ⟨hnot, hndr⟩
        rcases ih hndr with ⟨wS, hwSnd, hpre, hzero⟩
        have hxm' := hxm
        rcases hxm' with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨hc, heq, hsk⟩
        · have hcp : clusterProj m = clusterProj x := by simp [clusterProj, h1, h2, h3]
          have htr : ∀ {km} (q : S.Walk km (clusterProj y)), km = clusterProj x →
              q.edges.Nodup → (∀ e ∈ q.edges, ∃ p₁ p₂, s(p₁, p₂) ∈ rest.edges ∧
                T'.Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧ e = s(clusterProj p₁, clusterProj p₂)) →
              (q.length = 0 → ∀ z ∈ rest.support, clusterProj z = km) →
              ∃ q' : S.Walk (clusterProj x) (clusterProj y), q'.edges.Nodup ∧
                (∀ e ∈ q'.edges, ∃ p₁ p₂,
                  s(p₁, p₂) ∈ (SimpleGraph.Walk.cons hxm rest).edges ∧
                  T'.Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧ e = s(clusterProj p₁, clusterProj p₂)) ∧
                (q'.length = 0 → ∀ z ∈ (SimpleGraph.Walk.cons hxm rest).support,
                  clusterProj z = clusterProj x) := by
            rintro _ q rfl qnd qpre qz
            refine ⟨q, qnd, fun e he => ?_, fun h0 z hz => ?_⟩
            · rcases qpre e he with ⟨p₁, p₂, hm, ha, hpc, hee⟩
              exact ⟨p₁, p₂, List.mem_cons_of_mem _ hm, ha, hpc, hee⟩
            · rw [SimpleGraph.Walk.support_cons] at hz
              rcases List.mem_cons.1 hz with rfl | h
              · rfl
              · exact qz h0 z h
          exact htr wS hcp hwSnd hpre hzero
        · have hcp : clusterProj m = clusterProj x := by simp [clusterProj, h1, h2, h3]
          have htr : ∀ {km} (q : S.Walk km (clusterProj y)), km = clusterProj x →
              q.edges.Nodup → (∀ e ∈ q.edges, ∃ p₁ p₂, s(p₁, p₂) ∈ rest.edges ∧
                T'.Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧ e = s(clusterProj p₁, clusterProj p₂)) →
              (q.length = 0 → ∀ z ∈ rest.support, clusterProj z = km) →
              ∃ q' : S.Walk (clusterProj x) (clusterProj y), q'.edges.Nodup ∧
                (∀ e ∈ q'.edges, ∃ p₁ p₂,
                  s(p₁, p₂) ∈ (SimpleGraph.Walk.cons hxm rest).edges ∧
                  T'.Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧ e = s(clusterProj p₁, clusterProj p₂)) ∧
                (q'.length = 0 → ∀ z ∈ (SimpleGraph.Walk.cons hxm rest).support,
                  clusterProj z = clusterProj x) := by
            rintro _ q rfl qnd qpre qz
            refine ⟨q, qnd, fun e he => ?_, fun h0 z hz => ?_⟩
            · rcases qpre e he with ⟨p₁, p₂, hm, ha, hpc, hee⟩
              exact ⟨p₁, p₂, List.mem_cons_of_mem _ hm, ha, hpc, hee⟩
            · rw [SimpleGraph.Walk.support_cons] at hz
              rcases List.mem_cons.1 hz with rfl | h
              · rfl
              · exact qz h0 z h
          exact htr wS hcp hwSnd hpre hzero
        · refine ⟨SimpleGraph.Walk.cons hsk wS, List.nodup_cons.2 ⟨?_, hwSnd⟩,
            fun e he => ?_, fun h0 => by cases h0⟩
          · intro hm
            rcases hpre _ hm with ⟨p₁, p₂, hmr, ha, hpc, hee⟩
            have hsame := cross_inj (Or.inr (Or.inr ⟨hc, heq, hsk⟩)) hc ha hpc hee
            change s(x, m) ∉ rest.edges at hnot; exact hnot (hsame ▸ hmr)
          · rcases List.mem_cons.1 he with rfl | htl
            · exact ⟨x, m, List.mem_cons_self, Or.inr (Or.inr ⟨hc, heq, hsk⟩), hc, rfl⟩
            · rcases hpre e htl with ⟨p₁, p₂, hmr, ha, hpc, hee⟩
              exact ⟨p₁, p₂, List.mem_cons_of_mem _ hmr, ha, hpc, hee⟩
    rcases projClean p hcyc.edges_nodup with ⟨wS, hwSnd, _, hzero⟩
    by_cases hlen0 : wS.length = 0
    · have hall := hzero hlen0
      let fib : Bool × A × A → A := fun z => z.2.2 - z.2.1
      have fibWalk : ∀ {x y : Bool × A × A} (w : T'.Walk x y),
          (∀ z ∈ w.support, clusterProj z = clusterProj v) →
          ∃ wT : T.Walk (fib x) (fib y),
            wT.length = w.length ∧ wT.support = w.support.map fib := by
        intro x y w hw
        induction w with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl, by simp⟩
        | @cons x m y hxm rest ih =>
          have hx := hw x (by simp [SimpleGraph.Walk.support_cons])
          have hm := hw m (by simp [SimpleGraph.Walk.support_cons])
          have hTadj : T.Adj (fib x) (fib m) := by
            rcases hxm with ⟨h1, h2, _, ht⟩ | ⟨h1, h2, _, ht⟩ | ⟨hc, _, _⟩
            · have hv1 : v.1 = false := (Prod.mk.inj hx).1.symm.trans h1
              simpa [fib, hv1] using ht
            · have hv1 : v.1 = true := (Prod.mk.inj hx).1.symm.trans h1
              simpa [fib, hv1] using ht
            · exact (hc ((Prod.mk.inj hx).1.trans (Prod.mk.inj hm).1.symm)).elim
          rcases ih (fun z hz => hw z (by simp [SimpleGraph.Walk.support_cons, hz]))
            with ⟨wT, hwl, hws⟩
          exact ⟨SimpleGraph.Walk.cons hTadj wT, by simp [hwl],
            by simp [SimpleGraph.Walk.support_cons, hws]⟩
      rcases fibWalk p hall with ⟨wT, hwl, hws⟩
      have fib_inj : ∀ {a b : Bool × A × A},
          clusterProj a = clusterProj v → clusterProj b = clusterProj v →
          fib a = fib b → a = b := by
        rintro ⟨ca, aa, ba⟩ ⟨cb, ab, bb⟩ ha hb hf
        have hca : ca = v.1 := (Prod.mk.inj ha).1
        have hcb : cb = v.1 := (Prod.mk.inj hb).1
        cases hv1 : v.1
        · rw [hv1] at hca hcb; subst hca hcb
          have haa : aa = ab :=
            (by simpa [clusterProj, hv1] using (Prod.mk.inj ha).2 : aa = _).trans
            (by simpa [clusterProj, hv1] using (Prod.mk.inj hb).2 : ab = _).symm
          subst haa
          have hbb : ba = bb := sub_left_inj.1 (show ba - aa = bb - aa by simpa [fib, hv1] using hf)
          subst hbb; rfl
        · rw [hv1] at hca hcb; subst hca hcb
          have hbb : ba = bb :=
            (by simpa [clusterProj, hv1] using (Prod.mk.inj ha).2 : ba = _).trans
            (by simpa [clusterProj, hv1] using (Prod.mk.inj hb).2 : bb = _).symm
          subst hbb
          have haa : aa = ab :=
            sub_right_inj.1 (show ba - aa = ba - ab by simpa [fib, hv1] using hf)
          subst haa; rfl
      have hndT : wT.support.tail.Nodup := by
        rw [hws, ← List.map_tail]
        have hmem_tail : ∀ z ∈ p.support.tail, clusterProj z = clusterProj v :=
          fun z hz => hall z (List.mem_of_mem_tail hz)
        have nodup_map_on : ∀ (l : List (Bool × A × A)), l.Nodup →
            (∀ z ∈ l, clusterProj z = clusterProj v) → (l.map fib).Nodup := by
          intro l hl hcl
          induction l with
          | nil => exact List.nodup_nil
          | cons a tl ihl =>
            rcases List.nodup_cons.1 hl with ⟨ha, htl⟩
            refine List.nodup_cons.2 ⟨?_, ihl htl fun z hz => hcl z (List.mem_cons_of_mem a hz)⟩
            intro hm
            rcases List.mem_map.1 hm with ⟨b, hb, hbf⟩
            exact ha (fib_inj (hcl a List.mem_cons_self)
              (hcl b (List.mem_cons_of_mem a hb)) hbf.symm ▸ hb)
        exact nodup_map_on p.support.tail hcyc.support_nodup hmem_tail
      have hl3 : 3 ≤ wT.length := by rw [hwl]; exact hcyc.three_le_length
      exact hT.2.isAcyclic wT (isCycle_of_support_nodup hl3 hndT)
    · have hneS : ¬ wS.Nil := by
        intro hn; exact hlen0 (SimpleGraph.Walk.length_eq_zero_iff.2 hn)
      exact not_closed_trail_of_isAcyclic hS.2.isAcyclic wS hwSnd hneS
  exact ⟨⟨hle, ⟨hconn, hacyc⟩⟩, hint, hdiam_lift⟩

/-- **General finite abelian Cayley-cluster dual-lift theorem**: for every finite additive
commutative group `A`, every translation-invariant simple graph `G` on `A`, every `k ≥ 2`, and
every `k`-CIST family `T` of `G` such that each internal core `I_i = {u | IsInternalVertex (T i) u}`
is nonempty and its difference set `{u - v | u, v ∈ I_i}` generates `A` as an additive subgroup,
`cayleyClusterDual A G` admits a `k`-CIST family `T'` with zero new internal vertices, exact
internal-core sizes `|I(T'_i)| = 2 * |A| * |I_i|`, and explicit diameter transfer from the fiber
trees `T_i` and bipartite Cayley cluster trees `S_i`. -/
theorem cayleyClusterDual_cist_lift {A : Type*} [AddCommGroup A] [Fintype A]
    {G : SimpleGraph A} (htrans : IsTranslationInvariant G) {k : ℕ}
    {T : Fin k → SimpleGraph A} (hT : IsCISTFamily G T)
    (hne : ∀ i : Fin k, ({u : A | IsInternalVertex (T i) u}).Nonempty)
    (hgen : ∀ i : Fin k,
      AddSubgroup.closure
        {d : A | ∃ u v : A, IsInternalVertex (T i) u ∧ IsInternalVertex (T i) v ∧ d = u - v} = ⊤) :
    ∃ T' : Fin k → SimpleGraph (Bool × A × A),
      IsCISTFamily (cayleyClusterDual A G) T' ∧
      (∀ i : Fin k, ∀ p : Bool × A × A,
        IsInternalVertex (T' i) p ↔ IsInternalVertex (T i) (p.2.2 - p.2.1)) ∧
      (∀ (i : Fin k) [DecidablePred (IsInternalVertex (T i))]
          [DecidablePred (IsInternalVertex (T' i))],
        Fintype.card {p : Bool × A × A // IsInternalVertex (T' i) p} =
          2 * Fintype.card A * Fintype.card {u : A // IsInternalVertex (T i) u}) := by
  rcases (hasunuma_cist_iff G T).1 hT with ⟨hsp, hedg, hint⟩
  let H : Fin k → SimpleGraph (Bool × A) := fun i => bipInternalGraph (T i)
  have hHconn : ∀ i : Fin k, (H i).Connected := by
    intro i
    rcases hne i with ⟨u₀, hu₀⟩
    have hstep_gen : ∀ {d : A},
        d ∈ {w : A | ∃ u v : A, IsInternalVertex (T i) u ∧ IsInternalVertex (T i) v ∧ w = u - v} →
        ∀ a : A, (H i).Reachable (false, a) (false, a + d) := by
      rintro d ⟨u, v, hu, hv, rfl⟩ a
      have h1 : (H i).Adj (false, a) (true, a + u) :=
        ⟨by simp, by simpa [add_sub_cancel_left] using hu⟩
      have h2 : (H i).Adj (true, a + u) (false, a + (u - v)) :=
        ⟨by simp, by
          have heq : a + u - (a + (u - v)) = v :=
            eq_of_sub_eq_zero (by
              rw [sub_eq_iff_eq_add.2 (show a + u = v + (a + (u - v)) by
                rw [← add_assoc, add_comm v a, add_assoc, add_sub_cancel]), sub_self])
          simpa [heq] using hv⟩
      exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    let K : AddSubgroup A :=
      { carrier := {d : A | ∀ a : A, (H i).Reachable (false, a) (false, a + d)}
        zero_mem' := fun a => by simp
        add_mem' := fun {d₁ d₂} h₁ h₂ a => by
          rw [← add_assoc]; exact (h₁ a).trans (h₂ (a + d₁))
        neg_mem' := fun {d} hd a => by
          have := (hd (a + -d)).symm
          simpa [← add_assoc] using this }
    have hKtop : K = ⊤ :=
      top_unique ((hgen i) ▸ (AddSubgroup.closure_le K).2 fun d hd => hstep_gen hd)
    have hreach0 : ∀ q : Bool × A, (H i).Reachable (false, 0) q := by
      rintro ⟨c, x⟩
      cases c
      · have hx : x ∈ K := hKtop.symm ▸ AddSubgroup.mem_top x
        simpa using hx 0
      · have hx : x - u₀ ∈ K := hKtop.symm ▸ AddSubgroup.mem_top (x - u₀)
        have h1 : (H i).Reachable (false, 0) (false, x - u₀) := by simpa using hx 0
        have h2 : (H i).Adj (false, x - u₀) (true, x) :=
          ⟨by simp, by simpa [sub_sub_cancel] using hu₀⟩
        exact h1.trans (SimpleGraph.Adj.reachable h2)
    exact { preconnected := fun p q => (hreach0 p).symm.trans (hreach0 q)
            nonempty := ⟨(false, 0)⟩ }
  have hSex : ∀ i : Fin k, ∃ S : SimpleGraph (Bool × A), IsSpanningTree (H i) S :=
    fun i => exists_spanning_tree_of_connected (hHconn i)
  let S : Fin k → SimpleGraph (Bool × A) := fun i => Classical.choose (hSex i)
  have hSsp : ∀ i : Fin k, IsSpanningTree (H i) (S i) :=
    fun i => Classical.choose_spec (hSex i)
  let T' : Fin k → SimpleGraph (Bool × A × A) := fun i => dualLiftTree (T i) (S i)
  have hprops := fun i : Fin k => dualLiftTree_properties htrans (hsp i) (hSsp i)
  have hH_imp : ∀ (i : Fin k) {p q : Bool × A}, (H i).Adj p q →
      IsInternalVertex (T i) (if p.1 = false then q.2 - p.2 else p.2 - q.2) := by
    intro _ _ _ h; exact h.2
  refine ⟨T', (hasunuma_cist_iff _ T').2 ⟨fun i => (hprops i).1, ?_, ?_⟩,
    fun i => (hprops i).2.1, ?_⟩
  · intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro p q hi hj
    rcases hi with ⟨p0, q0, ha, hti⟩ | ⟨p1, q1, hb, hti⟩ | ⟨hc, heq, hsi⟩
    · rcases hj with ⟨_, _, _, htj⟩ | ⟨f1, _, _, _⟩ | ⟨fc, _, _⟩
      · exact (hedg hij).le_bot ⟨hti, htj⟩
      · exact Bool.false_ne_true (p0.symm.trans f1)
      · exact fc (p0.trans q0.symm)
    · rcases hj with ⟨f0, _, _, _⟩ | ⟨_, _, _, htj⟩ | ⟨fc, _, _⟩
      · exact Bool.false_ne_true (f0.symm.trans p1)
      · exact (hedg hij).le_bot ⟨hti, htj⟩
      · exact fc (p1.trans q1.symm)
    · rcases hj with ⟨f0, g0, _, _⟩ | ⟨f1, g1, _, _⟩ | ⟨_, _, hsj⟩
      · exact hc (f0.trans g0.symm)
      · exact hc (f1.trans g1.symm)
      · have hii := hH_imp i ((hSsp i).1 hsi)
        have hjj := hH_imp j ((hSsp j).1 hsj)
        rcases p with ⟨cp, ap, bp⟩; rcases q with ⟨cq, aq, bq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        cases cp <;> cases cq
        · exact hc rfl
        · exact hint hij (bp - ap) ⟨by simpa using hii, by simpa using hjj⟩
        · exact hint hij (bp - ap) ⟨by simpa using hii, by simpa using hjj⟩
        · exact hc rfl
  · intro i j hij p ⟨hi, hj⟩
    rw [(hprops i).2.1 p] at hi
    rw [(hprops j).2.1 p] at hj
    exact hint hij _ ⟨hi, hj⟩
  · intro i _ _
    let e : (Bool × A × {u : A // IsInternalVertex (T i) u}) ≃
        {p : Bool × A × A // IsInternalVertex (T' i) p} :=
      { toFun := fun ⟨c, a, u⟩ =>
          ⟨if c = false then (false, a, u.1 + a) else (true, a - u.1, a), by
            rw [(hprops i).2.1]
            cases c <;> simpa [add_sub_cancel_right, sub_sub_cancel] using u.2⟩
        invFun := fun ⟨⟨c, a, b⟩, hp⟩ =>
          ⟨c, if c = false then a else b, ⟨b - a, ((hprops i).2.1 (c, a, b)).1 hp⟩⟩
        left_inv := fun ⟨c, a, ⟨u, hu⟩⟩ => by
          cases c <;> simp [add_sub_cancel_right, sub_sub_cancel]
        right_inv := fun ⟨⟨c, a, b⟩, hp⟩ => by
          cases c <;> simp [sub_add_cancel, sub_sub_cancel] }
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, mul_assoc]

private abbrev elemTwoAddCommGroup (n : ℕ) : AddCommGroup (Fin n → Bool) where
  add := bitXor
  add_assoc := bitXor_assoc
  zero := bitZero n
  zero_add := zero_bitXor
  add_zero := bitXor_zero
  nsmul k x := if k % 2 = 0 then bitZero n else x
  nsmul_zero _ := rfl
  nsmul_succ k x := by
    change (if (k + 1) % 2 = 0 then bitZero n else x) =
      bitXor (if k % 2 = 0 then bitZero n else x) x
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_neg (by omega), zero_bitXor]
    · rw [if_neg h, if_pos (by omega), bitXor_self]
  neg := id
  zsmul k x := if k % 2 = 0 then bitZero n else x
  zsmul_zero' _ := rfl
  zsmul_succ' k x := by
    change (if ((k : ℤ) + 1) % 2 = 0 then bitZero n else x) =
      bitXor (if (k : ℤ) % 2 = 0 then bitZero n else x) x
    by_cases h : (k : ℤ) % 2 = 0
    · rw [if_pos h, if_neg (by omega), zero_bitXor]
    · rw [if_neg h, if_pos (by omega), bitXor_self]
  zsmul_neg' k x := by
    change (if Int.negSucc k % 2 = 0 then bitZero n else x) =
      if ((k + 1 : ℕ) : ℤ) % 2 = 0 then bitZero n else x
    have he : Int.negSucc k % 2 = 0 ↔ ((k + 1 : ℕ) : ℤ) % 2 = 0 := by omega
    by_cases h : ((k + 1 : ℕ) : ℤ) % 2 = 0
    · rw [if_pos (he.2 h), if_pos h]
    · rw [if_neg (he.1.mt h), if_neg h]
  neg_add_cancel := bitXor_self
  add_comm := bitXor_comm

/-- **Quantitative dual-cube CIST lift with zero new internal vertices and sharp diameter
transfer**: for every `n ≥ 2`, `k ≥ 2`, and `k`-CIST family `T` of `Q_n`, there exists a `k`-CIST
family `T'` of `F_{n + 1}` such that for every `i : Fin k`:
(1) `|I(T'_i)| = 2^(n + 1) * |I(T_i)|`, and
(2) for every `D : ℕ`, if `T_i` has diameter at most `D`, then `T'_i` has diameter at most
`(2 * n + 2) * D + (2 * n + 1)`. -/
theorem dualCube_cist_lift_with_structure {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {T : Fin k → SimpleGraph (Fin n → Bool)} (hT : IsCISTFamily (hypercube n) T) :
    ∃ T' : Fin k → SimpleGraph (Fin (2 * (n + 1) - 1) → Bool),
      IsCISTFamily (dualCube (n + 1)) T' ∧
      (∀ (i : Fin k) [DecidablePred (IsInternalVertex (T i))]
          [DecidablePred (IsInternalVertex (T' i))],
        Fintype.card {v // IsInternalVertex (T' i) v} =
          2 ^ (n + 1) * Fintype.card {u // IsInternalVertex (T i) u}) ∧
      (∀ (i : Fin k) (D : ℕ),
        HasDiameterAtMost (T i) D → HasDiameterAtMost (T' i) ((2 * n + 2) * D + (2 * n + 1))) := by
  let _ : AddCommGroup (Fin n → Bool) := elemTwoAddCommGroup n
  have hsub_eq : ∀ u v : Fin n → Bool, u - v = bitXor u v := fun _ _ => rfl
  have hadd_eq : ∀ u v : Fin n → Bool, u + v = bitXor u v := fun _ _ => rfl
  have htrans : IsTranslationInvariant (hypercube n) := fun a x y =>
    hypercube_adj_bitXor_right a x y
  rcases (hasunuma_cist_iff (hypercube n) T).1 hT with ⟨hsp, hedg, hint⟩
  have hcore := fun i : Fin k => hypercube_cist_cores_generate hn hk hT i
  have hSex : ∀ i : Fin k, ∃ S : SimpleGraph (Bool × (Fin n → Bool)),
      IsSpanningTree (bipCayleyGraph n {u | IsInternalVertex (T i) u}) S ∧
      HasDiameterAtMost S (2 * n + 1) :=
    fun i => bipCayley_spanning_tree_diameter n (hcore i).1 (hcore i).2
  let S : Fin k → SimpleGraph (Bool × (Fin n → Bool)) := fun i => Classical.choose (hSex i)
  have hSsp : ∀ i : Fin k,
      IsSpanningTree (bipCayleyGraph n {u | IsInternalVertex (T i) u}) (S i) :=
    fun i => (Classical.choose_spec (hSex i)).1
  have hSdiam : ∀ i : Fin k, HasDiameterAtMost (S i) (2 * n + 1) :=
    fun i => (Classical.choose_spec (hSex i)).2
  have hSsp' : ∀ i : Fin k, IsSpanningTree (bipInternalGraph (T i)) (S i) := by
    intro i
    refine ⟨fun p q h => ?_, (hSsp i).2⟩
    rcases (hSsp i).1 h with ⟨hc, hm⟩
    refine ⟨hc, ?_⟩
    cases hp1 : p.1
    · simp only [↓reduceIte, hsub_eq]; rwa [bitXor_comm]
    · simp only [Bool.true_eq_false, ↓reduceIte, hsub_eq]; exact hm
  let Tm : Fin k → SimpleGraph (Bool × (Fin n → Bool) × (Fin n → Bool)) :=
    fun i => dualLiftTree (T i) (S i)
  have hprops := fun i : Fin k => dualLiftTree_properties htrans (hsp i) (hSsp' i)
  have hTm : IsCISTFamily (cayleyClusterDual (Fin n → Bool) (hypercube n)) Tm := by
    refine (hasunuma_cist_iff _ Tm).2 ⟨fun i => (hprops i).1, ?_, ?_⟩
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      intro p q hi hj
      rcases hi with ⟨p0, q0, _, hti⟩ | ⟨p1, q1, _, hti⟩ | ⟨hc, heq, hsi⟩
      · rcases hj with ⟨_, _, _, htj⟩ | ⟨f1, _, _, _⟩ | ⟨fc, _, _⟩
        · exact (hedg hij).le_bot ⟨hti, htj⟩
        · exact Bool.false_ne_true (p0.symm.trans f1)
        · exact fc (p0.trans q0.symm)
      · rcases hj with ⟨f0, _, _, _⟩ | ⟨_, _, _, htj⟩ | ⟨fc, _, _⟩
        · exact Bool.false_ne_true (f0.symm.trans p1)
        · exact (hedg hij).le_bot ⟨hti, htj⟩
        · exact fc (p1.trans q1.symm)
      · rcases hj with ⟨f0, g0, _, _⟩ | ⟨f1, g1, _, _⟩ | ⟨_, _, hsj⟩
        · exact hc (f0.trans g0.symm)
        · exact hc (f1.trans g1.symm)
        · have hii := ((hSsp i).1 hsi).2
          have hjj := ((hSsp j).1 hsj).2
          rcases p with ⟨cp, ap, bp⟩; rcases q with ⟨cq, aq, bq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          cases cp <;> cases cq
          · exact hc rfl
          · exact hint hij (bitXor ap bp) ⟨hii, hjj⟩
          · exact hint hij (bitXor bp ap) ⟨hii, hjj⟩
          · exact hc rfl
    · intro i j hij p ⟨hi, hj⟩
      rw [(hprops i).2.1 p] at hi
      rw [(hprops j).2.1 p] at hj
      exact hint hij _ ⟨hi, hj⟩
  let φ := dualCubeIso n
  let T' : Fin k → SimpleGraph (Fin (2 * (n + 1) - 1) → Bool) :=
    fun i => SimpleGraph.comap φ.symm (Tm i)
  let hφi : ∀ i : Fin k, Tm i ≃g T' i := fun i =>
    { toEquiv := φ.toEquiv
      map_rel_iff' := by intro x y; simp [T'] }
  have hint_eq : ∀ (i : Fin k) (v : Fin (2 * (n + 1) - 1) → Bool),
      IsInternalVertex (T' i) v ↔ IsInternalVertex (Tm i) (φ.symm v) := by
    intro i v
    constructor
    · rintro ⟨a, b, hab, h1, h2⟩
      exact ⟨φ.symm a, φ.symm b, fun h => hab (φ.symm.injective h), h1, h2⟩
    · rintro ⟨a, b, hab, h1, h2⟩
      exact ⟨φ a, φ b, fun h => hab (φ.injective h),
        by simpa [T'] using h1, by simpa [T'] using h2⟩
  rcases (hasunuma_cist_iff _ Tm).1 hTm with ⟨hspM, hedgM, hintM⟩
  have hT' : IsCISTFamily (dualCube (n + 1)) T' := by
    refine (hasunuma_cist_iff _ T').2 ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨fun x y h => (φ.symm.map_rel_iff).1 ((hspM i).1 h),
        (hφi i).isTree_iff.1 (hspM i).2⟩
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      intro x y hi hj
      exact (hedgM hij).le_bot ⟨hi, hj⟩
    · intro i j hij v ⟨hi, hj⟩
      exact hintM hij (φ.symm v) ⟨(hint_eq i v).1 hi, (hint_eq j v).1 hj⟩
  refine ⟨T', hT', ?_, ?_⟩
  · intro i _ _
    let e : (Bool × (Fin n → Bool) × {u // IsInternalVertex (T i) u}) ≃
        {v // IsInternalVertex (T' i) v} :=
      { toFun := fun ⟨c, a, u⟩ =>
          let p : Bool × (Fin n → Bool) × (Fin n → Bool) :=
            if c = false then (false, a, bitXor u.1 a) else (true, bitXor u.1 a, a)
          ⟨φ p, (hint_eq i (φ p)).2 (by
            rw [φ.symm_apply_apply]
            rw [(hprops i).2.1]
            cases c <;> simpa [p, hsub_eq, bitXor_cancel_right,
              bitXor_comm a (bitXor u.1 a)] using u.2)⟩
        invFun := fun ⟨v, hv⟩ =>
          let p := φ.symm v
          ⟨p.1, if p.1 = false then p.2.1 else p.2.2,
            ⟨if p.1 = false then bitXor p.2.2 p.2.1 else bitXor p.2.1 p.2.2, by
              have := ((hprops i).2.1 p).1 ((hint_eq i v).1 hv)
              rcases p with ⟨c, a, b⟩
              cases c <;> simpa [hsub_eq, bitXor_comm] using this⟩⟩
        left_inv := fun ⟨c, a, ⟨u, hu⟩⟩ => by
          cases c <;> simp [bitXor_cancel_right]
        right_inv := fun ⟨v, hv⟩ => by
          apply Subtype.ext
          have : ∀ p : Bool × (Fin n → Bool) × (Fin n → Bool),
              (if p.1 = false then
                (false, p.2.1, bitXor (bitXor p.2.2 p.2.1) p.2.1)
              else
                (true, bitXor (bitXor p.2.1 p.2.2) p.2.2, p.2.2)) = p := by
            rintro ⟨c, a, b⟩; cases c <;> simp [bitXor_cancel_right]
          dsimp
          have h1 : (if (φ.symm v).1 = false then
              (false, if (φ.symm v).1 = false then (φ.symm v).2.1 else (φ.symm v).2.2,
                bitXor (if (φ.symm v).1 = false then bitXor (φ.symm v).2.2 (φ.symm v).2.1
                  else bitXor (φ.symm v).2.1 (φ.symm v).2.2)
                  (if (φ.symm v).1 = false then (φ.symm v).2.1 else (φ.symm v).2.2))
            else
              (true,
                bitXor (if (φ.symm v).1 = false then bitXor (φ.symm v).2.2 (φ.symm v).2.1
                  else bitXor (φ.symm v).2.1 (φ.symm v).2.2)
                  (if (φ.symm v).1 = false then (φ.symm v).2.1 else (φ.symm v).2.2),
                if (φ.symm v).1 = false then (φ.symm v).2.1 else (φ.symm v).2.2)) = φ.symm v := by
            rcases φ.symm v with ⟨c, a, b⟩; cases c <;> simp [bitXor_cancel_right]
          rw [h1, φ.apply_symm_apply] }
    have _ := hadd_eq
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← mul_assoc, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
  · intro i D hD x y
    have hm_diam := (hprops i).2.2 D (2 * n + 1) hD (hSdiam i) (φ.symm x) (φ.symm y)
    rcases hm_diam with ⟨wm, hwm⟩
    have hex : ∀ {a b} (w : (Tm i).Walk a b) {x' y'}, φ a = x' → φ b = y' →
        ∃ q : (T' i).Walk x' y', q.length = w.length := by
      rintro a b w _ _ rfl rfl
      exact ⟨(w.map (hφi i).toHom).copy (by rfl) (by rfl), by simp⟩
    have hex' := hex wm (φ.apply_symm_apply x) (φ.apply_symm_apply y)
    rcases hex' with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; simpa using hwm⟩

private lemma hypercube_one_not_two_cists {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasCISTs (hypercube 1) k := by
  rintro ⟨T, hT⟩
  rcases (hasunuma_cist_iff (hypercube 1) T).1 hT with ⟨hsp, hedg, _⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let u : Fin 1 → Bool := fun _ => false
  let v : Fin 1 → Bool := fun _ => true
  have huv : u ≠ v := fun h => by have := congrFun h 0; simp [u, v] at this
  have huniq_adj : ∀ i : Fin k, (T i).Adj u v := by
    intro i
    have step : ∀ {x y : Fin 1 → Bool}, (T i).Walk x y → x ≠ y → (T i).Adj x y := by
      intro x y w hxy; cases w with
      | nil => exact (hxy rfl).elim
      | @cons _ w _ hxw _ =>
        have hne : x ≠ w := (T i).ne_of_adj hxw
        have hwy : w = y := funext fun j => by
          fin_cases j
          cases hx0 : x 0 <;> cases hw0 : w 0 <;> cases hy0 : y 0
          · exact (hne (funext fun t => by fin_cases t; exact hx0.trans hw0.symm)).elim
          · exact (hne (funext fun t => by fin_cases t; exact hx0.trans hw0.symm)).elim
          · exact (hxy (funext fun t => by fin_cases t; exact hx0.trans hy0.symm)).elim
          · exact hw0.trans hy0.symm
          · exact hw0.trans hy0.symm
          · exact (hxy (funext fun t => by fin_cases t; exact hx0.trans hy0.symm)).elim
          · exact (hne (funext fun t => by fin_cases t; exact hx0.trans hw0.symm)).elim
          · exact (hne (funext fun t => by fin_cases t; exact hx0.trans hw0.symm)).elim
        exact hwy ▸ hxw
    rcases (hsp i).2.connected.preconnected u v with ⟨p⟩
    exact step p huv
  exact (hedg h01).le_bot ⟨huniq_adj i₀, huniq_adj i₁⟩

private lemma hypercube_connected (n : ℕ) : (hypercube n).Connected := by
  have hreach : ∀ (m : ℕ) (u v : Fin n → Bool),
      (Finset.univ.filter fun i : Fin n => u i ≠ v i).card = m →
      (hypercube n).Reachable u v := by
    intro m
    induction m with
    | zero =>
      intro u v h0
      have huv : u = v := funext fun i => Classical.byContradiction fun hne => by
        have : i ∈ Finset.univ.filter (fun j : Fin n => u j ≠ v j) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
        rw [Finset.card_eq_zero.1 h0] at this; cases this
      exact huv ▸ SimpleGraph.Reachable.refl u
    | succ m ih =>
      intro u v hm
      have hne : (Finset.univ.filter fun i : Fin n => u i ≠ v i).Nonempty :=
        Finset.card_pos.1 (by omega)
      rcases hne with ⟨i₀, hi₀⟩
      have hui : u i₀ ≠ v i₀ := (Finset.mem_filter.1 hi₀).2
      let u' := bitFlip u i₀
      have heq_f : (Finset.univ.filter fun i : Fin n => u' i ≠ v i) =
          (Finset.univ.filter fun i : Fin n => u i ≠ v i).erase i₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hj : j = i₀
        · subst hj; simp only [u', bitFlip, ↓reduceIte, ne_self_iff_false, false_and, iff_false]
          revert hui; cases u j <;> cases v j <;> simp
        · simp [u', bitFlip, hj]
      have hcard' : (Finset.univ.filter fun i : Fin n => u' i ≠ v i).card = m := by
        rw [heq_f, Finset.card_erase_of_mem hi₀, hm]; rfl
      exact (SimpleGraph.Adj.reachable (hypercube_adj_bitFlip u i₀)).trans (ih u' v hcard')
  exact { preconnected := fun u v => hreach _ u v rfl
          nonempty := ⟨bitZero n⟩ }

private lemma dualCube_connected {m : ℕ} (hm : 1 ≤ m) : (dualCube m).Connected := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hmodel : (cayleyClusterDual (Fin n → Bool) (hypercube n)).Connected := by
    have hQ := hypercube_connected n
    have hfiber0 : ∀ a x y : Fin n → Bool,
        (cayleyClusterDual (Fin n → Bool) (hypercube n)).Reachable (false, a, x) (false, a, y) := by
      intro a x y
      rcases hQ.preconnected x y with ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u z v huz _ ih =>
        exact (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl, rfl, huz⟩)).trans ih
    have hfiber1 : ∀ b x y : Fin n → Bool,
        (cayleyClusterDual (Fin n → Bool) (hypercube n)).Reachable (true, x, b) (true, y, b) := by
      intro b x y
      rcases hQ.preconnected x y with ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u z v huz _ ih =>
        exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl, rfl, huz⟩))).trans ih
    have hto0 : ∀ p : Bool × (Fin n → Bool) × (Fin n → Bool),
        (cayleyClusterDual (Fin n → Bool) (hypercube n)).Reachable p
          (false, bitZero n, bitZero n) := by
      rintro ⟨c, a, b⟩
      cases c
      · have h1 := hfiber0 a b (bitZero n)
        have h2 : (cayleyClusterDual (Fin n → Bool) (hypercube n)).Adj
            (false, a, bitZero n) (true, a, bitZero n) := Or.inr (Or.inr ⟨by simp, rfl⟩)
        have h3 := hfiber1 (bitZero n) a (bitZero n)
        have h4 : (cayleyClusterDual (Fin n → Bool) (hypercube n)).Adj
            (true, bitZero n, bitZero n) (false, bitZero n, bitZero n) :=
          Or.inr (Or.inr ⟨by simp, rfl⟩)
        exact h1.trans ((SimpleGraph.Adj.reachable h2).trans
          (h3.trans (SimpleGraph.Adj.reachable h4)))
      · have h1 := hfiber1 b a (bitZero n)
        have h2 : (cayleyClusterDual (Fin n → Bool) (hypercube n)).Adj
            (true, bitZero n, b) (false, bitZero n, b) := Or.inr (Or.inr ⟨by simp, rfl⟩)
        have h3 := hfiber0 (bitZero n) b (bitZero n)
        exact h1.trans ((SimpleGraph.Adj.reachable h2).trans h3)
    exact { preconnected := fun p q => (hto0 p).trans (hto0 q).symm
            nonempty := ⟨(false, bitZero n, bitZero n)⟩ }
  exact (dualCubeIso n).connected_iff.1 hmodel

private lemma hasCISTs_one_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : HasCISTs G 1 := by
  rcases exists_spanning_tree_of_connected hG with ⟨T, hT⟩
  exact ⟨fun _ => T, fun _ => hT, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

/-- **Main Theorem (Lalou, Mbarek, Skender, and Togni, Section 5, Conjecture 1)**: for every
`n ≥ 1` and `k ≥ 2`, if the `n`-dimensional hypercube `Q_n` has `k` completely independent spanning
trees, then the `(n + 1)`-dimensional dual-cube `F_{n + 1}` also has `k` completely independent
spanning trees. -/
theorem dualCube_cist_of_hypercube_cist (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (h : HasCISTs (hypercube n) k) : HasCISTs (dualCube (n + 1)) k := by
  by_cases hn1 : n = 1
  · subst hn1; exact (hypercube_one_not_two_cists hk h).elim
  · have hn2 : 2 ≤ n := by omega
    rcases h with ⟨T, hT⟩
    rcases dualCube_cist_lift_with_structure hn2 hk hT with ⟨T', hT', _, _⟩
    exact ⟨T', hT'⟩

/-- Unrestricted extension of the main theorem to all `n ≥ 1` and `k ≥ 1`. -/
theorem dualCube_cist_of_hypercube_cist_all (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : HasCISTs (hypercube n) k) : HasCISTs (dualCube (n + 1)) k := by
  by_cases hk1 : k = 1
  · subst hk1; exact hasCISTs_one_of_connected (dualCube_connected (by omega))
  · exact dualCube_cist_of_hypercube_cist n k hn (by omega) h

/-! ## Section 5: Iterated dual-cubes `D^t(Q_n)` for all depths `t ≥ 0` -/

private def iterMul (n : ℕ) : ∀ t : ℕ, IterDualVert n t → IterDualVert n t → IterDualVert n t
  | 0, x, y => bitXor x y
  | t + 1, p, q =>
    if p.1 = false then (q.1, iterMul n t p.2.1 q.2.1, iterMul n t p.2.2 q.2.2)
    else (!q.1, iterMul n t p.2.1 q.2.2, iterMul n t p.2.2 q.2.1)

private def iterOne (n : ℕ) : ∀ t : ℕ, IterDualVert n t
  | 0 => bitZero n
  | t + 1 => (false, iterOne n t, iterOne n t)

private def iterInv (n : ℕ) : ∀ t : ℕ, IterDualVert n t → IterDualVert n t
  | 0, x => x
  | t + 1, p =>
    if p.1 = false then (false, iterInv n t p.2.1, iterInv n t p.2.2)
    else (true, iterInv n t p.2.2, iterInv n t p.2.1)

private lemma iterMul_inv_left (n : ℕ) :
    ∀ (t : ℕ) (a x : IterDualVert n t), iterMul n t (iterInv n t a) (iterMul n t a x) = x
  | 0, a, x => bitXor_cancel_left a x
  | t + 1, ⟨ca, aa, ba⟩, ⟨cx, ax, bx⟩ => by
    cases ca <;> cases cx <;> simp [iterMul, iterInv, iterMul_inv_left n t] <;> rfl

private lemma iterMul_left_inv (n : ℕ) :
    ∀ (t : ℕ) (a x : IterDualVert n t), iterMul n t a (iterMul n t (iterInv n t a) x) = x
  | 0, a, x => bitXor_cancel_left a x
  | t + 1, ⟨ca, aa, ba⟩, ⟨cx, ax, bx⟩ => by
    cases ca <;> cases cx <;> simp [iterMul, iterInv, iterMul_left_inv n t] <;> rfl

private lemma iterMul_adj (n : ℕ) : ∀ (t : ℕ) (a x y : IterDualVert n t),
    (iteratedDualCube n t).Adj (iterMul n t a x) (iterMul n t a y) ↔
      (iteratedDualCube n t).Adj x y
  | 0, a, x, y => by
    rw [iterMul, iterMul, bitXor_comm a x, bitXor_comm a y]
    exact hypercube_adj_bitXor_right a x y
  | t + 1, a, x, y => by
    have fwd : ∀ p u v : IterDualVert n (t + 1), (iteratedDualCube n (t + 1)).Adj u v →
        (iteratedDualCube n (t + 1)).Adj (iterMul n (t + 1) p u) (iterMul n (t + 1) p v) := by
      rintro ⟨cp, ap, bp⟩ ⟨cu, au, bu⟩ ⟨cv, av, bv⟩ h
      rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · dsimp at h1 h2 h3 h4; subst h1 h2 h3
        cases cp
        · exact Or.inl ⟨rfl, rfl, rfl, (iterMul_adj n t bp bu bv).2 h4⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, (iterMul_adj n t ap bu bv).2 h4⟩)
      · dsimp at h1 h2 h3 h4; subst h1 h2 h3
        cases cp
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, (iterMul_adj n t ap au av).2 h4⟩)
        · exact Or.inl ⟨rfl, rfl, rfl, (iterMul_adj n t bp au av).2 h4⟩
      · dsimp at h1 h2; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        cases cp
        · exact Or.inr (Or.inr ⟨h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨fun e => h1 (Bool.not_inj e), rfl⟩)
    exact ⟨fun h => by simpa only [iterMul_inv_left] using fwd (iterInv n (t + 1) a) _ _ h,
      fwd a x y⟩

private def iterXorChar (n : ℕ) : ∀ t : ℕ, IterDualVert n t → (Fin n → Bool)
  | 0, x => x
  | t + 1, p => bitXor (iterXorChar n t p.2.1) (iterXorChar n t p.2.2)

private lemma iterXorChar_one (n : ℕ) : ∀ t : ℕ, iterXorChar n t (iterOne n t) = bitZero n
  | 0 => rfl
  | t + 1 => by simp [iterOne, iterXorChar, iterXorChar_one n t, bitXor_self]

private lemma iterXorChar_mul (n : ℕ) : ∀ (t : ℕ) (p q : IterDualVert n t),
    iterXorChar n t (iterMul n t p q) = bitXor (iterXorChar n t p) (iterXorChar n t q)
  | 0, _, _ => rfl
  | t + 1, ⟨cp, ap, bp⟩, ⟨cq, aq, bq⟩ => by
    cases cp <;>
      (simp only [iterMul, iterXorChar, ↓reduceIte, Bool.true_eq_false, iterXorChar_mul n t]
       funext j; dsimp [bitXor]
       cases iterXorChar n t ap j <;> cases iterXorChar n t bp j <;>
         cases iterXorChar n t aq j <;> cases iterXorChar n t bq j <;> rfl)

private lemma iterXorChar_inv (n : ℕ) : ∀ (t : ℕ) (p : IterDualVert n t),
    iterXorChar n t (iterInv n t p) = iterXorChar n t p
  | 0, _ => rfl
  | t + 1, ⟨c, a, b⟩ => by
    cases c <;> simp [iterInv, iterXorChar, iterXorChar_inv n t, bitXor_comm]

private def iterLiftVec (n : ℕ) : ∀ t : ℕ, (Fin n → Bool) → IterDualVert n t
  | 0, u => u
  | t + 1, u => (false, iterOne n t, iterLiftVec n t u)

private lemma iterXorChar_lift (n : ℕ) : ∀ (t : ℕ) (u : Fin n → Bool),
    iterXorChar n t (iterLiftVec n t u) = u
  | 0, _ => rfl
  | t + 1, u => by
    simp [iterLiftVec, iterXorChar, iterXorChar_one, iterXorChar_lift n t, zero_bitXor]

private abbrev iterFintypeAux (n : ℕ) : ∀ t : ℕ, Fintype (IterDualVert n t)
  | 0 => Pi.instFintype
  | t + 1 =>
    let _ : Fintype (IterDualVert n t) := iterFintypeAux n t
    instFintypeProd Bool (IterDualVert n t × IterDualVert n t)

/-- **Iterated dual-cube CIST lift**: for every `n ≥ 2`, `k ≥ 2`, and iteration depth `t : ℕ`, if
`Q_n` has `k` CISTs, then the `t`-fold iterated dual-cube `iteratedDualCube n t` also has `k`
CISTs (and `iteratedDualCube n 1` is isomorphic to `F_{n + 1}`). -/
theorem iteratedDualCube_cist_lift (n k t : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (h : HasCISTs (hypercube n) k) : HasCISTs (iteratedDualCube n t) k := by
  rcases h with ⟨T₀, hT₀⟩
  have hgen₀ := hypercube_cist_cores_generate hn hk hT₀
  have hind : ∀ s : ℕ, ∃ Ts : Fin k → SimpleGraph (IterDualVert n s),
      IsCISTFamily (iteratedDualCube n s) Ts ∧
      (∀ (i : Fin k) (x : IterDualVert n s),
        IsInternalVertex (Ts i) x ↔ IsInternalVertex (T₀ i) (iterXorChar n s x)) := by
    intro s
    induction s with
    | zero => exact ⟨T₀, hT₀, fun _ _ => Iff.rfl⟩
    | succ s ih =>
      rcases ih with ⟨Ts, hTs, hIs⟩
      rcases (hasunuma_cist_iff _ Ts).1 hTs with ⟨hsp, hedg, hint⟩
      let _ : Fintype (IterDualVert n s) := iterFintypeAux n s
      let χ := iterXorChar n s
      let Hi : Fin k → SimpleGraph (Bool × IterDualVert n s) := fun i =>
        { Adj := fun p q => p.1 ≠ q.1 ∧ IsInternalVertex (T₀ i) (bitXor (χ p.2) (χ q.2))
          symm := ⟨fun p q ⟨hc, hm⟩ => ⟨hc.symm, bitXor_comm (χ p.2) (χ q.2) ▸ hm⟩⟩
          loopless := ⟨fun _ ⟨hc, _⟩ => hc rfl⟩ }
      have hHi_conn : ∀ i : Fin k, (Hi i).Connected := fun i => by
        rcases (hgen₀ i).1 with ⟨u₀, hu₀⟩
        rcases bipCayley_spanning_tree_diameter n (hgen₀ i).1 (hgen₀ i).2 with ⟨Sb, hSb, _⟩
        have hlift : ∀ {k₁ k₂ : Bool × (Fin n → Bool)}
            (_ : (bipCayleyGraph n {u | IsInternalVertex (T₀ i) u}).Walk k₁ k₂)
            (p q : Bool × IterDualVert n s),
            (p.1, χ p.2) = k₁ → (q.1, χ q.2) = k₂ → (Hi i).Reachable p q := by
          intro k₁ k₂ wb
          induction wb with
          | nil =>
            intro p q hp hq
            have hc : p.1 = q.1 := (Prod.mk.inj (hp.trans hq.symm)).1
            have hx : χ p.2 = χ q.2 := (Prod.mk.inj (hp.trans hq.symm)).2
            let mid : Bool × IterDualVert n s := (!p.1, iterLiftVec n s (bitXor (χ p.2) u₀))
            have h1 : (Hi i).Adj p mid :=
              ⟨by dsimp [mid]; cases p.1 <;> simp,
               by simpa [mid, χ, iterXorChar_lift, bitXor_cancel_left] using hu₀⟩
            have h2 : (Hi i).Adj mid q :=
              ⟨by dsimp [mid]; rw [← hc]; cases p.1 <;> simp,
               by simpa [mid, χ, iterXorChar_lift, ← hx, bitXor_comm (bitXor _ _),
                 bitXor_cancel_left] using hu₀⟩
            exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
          | @cons k₁ km k₂ hkm rest ihr =>
            intro p q hp hq
            let mid : Bool × IterDualVert n s := (km.1, iterLiftVec n s km.2)
            have h1 : (Hi i).Adj p mid := by
              rcases hkm with ⟨hc, hm⟩
              refine ⟨by rw [(Prod.mk.inj hp).1]; exact hc, ?_⟩
              simpa [mid, χ, iterXorChar_lift, (Prod.mk.inj hp).2] using hm
            exact (SimpleGraph.Adj.reachable h1).trans
              (ihr mid q (by simp [mid, χ, iterXorChar_lift]) hq)
        exact { preconnected := fun p q => by
                  rcases hSb.2.connected.preconnected (p.1, χ p.2) (q.1, χ q.2) with ⟨ws⟩
                  exact hlift (ws.map (SimpleGraph.Hom.ofLE hSb.1)) p q rfl rfl
                nonempty := ⟨(false, iterOne n s)⟩ }
      let Si : Fin k → SimpleGraph (Bool × IterDualVert n s) :=
        fun i => Classical.choose (exists_spanning_tree_of_connected (hHi_conn i))
      have hSsp : ∀ i : Fin k, IsSpanningTree (Hi i) (Si i) :=
        fun i => Classical.choose_spec (exists_spanning_tree_of_connected (hHi_conn i))
      let fibCoord : IterDualVert n (s + 1) → IterDualVert n s := fun p =>
        if p.1 = false then iterMul n s (iterInv n s p.2.1) p.2.2
        else iterMul n s (iterInv n s p.2.2) p.2.1
      have hχ_fib : ∀ p : IterDualVert n (s + 1),
          χ (fibCoord p) = iterXorChar n (s + 1) p := by
        rintro ⟨c, a, b⟩
        cases c <;>
          simp [fibCoord, χ, iterXorChar, iterXorChar_mul, iterXorChar_inv, bitXor_comm]
      let Tnext : Fin k → SimpleGraph (IterDualVert n (s + 1)) := fun i =>
        { Adj := fun p q =>
            (p.1 = false ∧ q.1 = false ∧ p.2.1 = q.2.1 ∧ (Ts i).Adj (fibCoord p) (fibCoord q)) ∨
            (p.1 = true ∧ q.1 = true ∧ p.2.2 = q.2.2 ∧ (Ts i).Adj (fibCoord p) (fibCoord q)) ∨
            (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ (Si i).Adj (clusterProj p) (clusterProj q))
          symm := ⟨fun _ _ h =>
            h.imp (fun ⟨g1, g2, g3, g4⟩ => ⟨g2, g1, g3.symm, g4.symm⟩)
              (fun h' => h'.imp (fun ⟨g1, g2, g3, g4⟩ => ⟨g2, g1, g3.symm, g4.symm⟩)
                (fun ⟨g1, g2, g3⟩ => ⟨g1.symm, g2.symm, g3.symm⟩))⟩
          loopless := ⟨fun _ h =>
            h.elim (fun ⟨_, _, _, g4⟩ => (Ts i).ne_of_adj g4 rfl)
              (fun h' => h'.elim (fun ⟨_, _, _, g4⟩ => (Ts i).ne_of_adj g4 rfl)
                (fun ⟨g1, _, _⟩ => g1 rfl))⟩ }
      have hint_next : ∀ (i : Fin k) (p : IterDualVert n (s + 1)),
          IsInternalVertex (Tnext i) p ↔
            IsInternalVertex (T₀ i) (iterXorChar n (s + 1) p) := by
        intro i p; rw [← hχ_fib p, ← hIs i (fibCoord p)]
        rcases p with ⟨c, a, b⟩
        constructor
        · rintro ⟨q₁, q₂, hq, h1, h2⟩
          have step : ∀ {q}, (Tnext i).Adj (c, a, b) q →
              (clusterProj q = clusterProj (c, a, b) ∧
                (Ts i).Adj (fibCoord (c, a, b)) (fibCoord q)) ∨
              IsInternalVertex (Ts i) (fibCoord (c, a, b)) := by
            intro q h
            rcases h with ⟨g1, g2, g3, gt⟩ | ⟨g1, g2, g3, gt⟩ | ⟨gc, ge, gs⟩
            · rcases q with ⟨cq, aq, bq⟩; dsimp at g1 g2 g3
              exact Or.inl ⟨by simp [clusterProj, g1, g2, g3], gt⟩
            · rcases q with ⟨cq, aq, bq⟩; dsimp at g1 g2 g3
              exact Or.inl ⟨by simp [clusterProj, g1, g2, g3], gt⟩
            · right; rw [hIs i]
              have hf0 : iterXorChar n s (fibCoord (c, a, b)) =
                  iterXorChar n (s + 1) (c, a, b) := hχ_fib (c, a, b)
              rw [hf0]
              have hi := ((hSsp i).1 gs).2
              rcases q with ⟨cq, aq, bq⟩; dsimp at gc ge
              rcases Prod.mk.inj ge.symm with ⟨rfl, rfl⟩
              cases c <;> cases cq
              · exact (gc rfl).elim
              · simpa [clusterProj, iterXorChar, χ] using hi
              · simpa [clusterProj, iterXorChar, χ, bitXor_comm] using hi
              · exact (gc rfl).elim
          have finj : ∀ {q₁ q₂ : IterDualVert n (s + 1)},
              clusterProj q₁ = clusterProj (c, a, b) →
              clusterProj q₂ = clusterProj (c, a, b) →
              fibCoord q₁ = fibCoord q₂ → q₁ = q₂ := by
            rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ k1 k2 hf
            have e1 : c₁ = c := (Prod.mk.inj k1).1
            have e2 : c₂ = c := (Prod.mk.inj k2).1
            cases c <;> subst e1 e2
            · have ha1 : a₁ = a := by simpa [clusterProj] using (Prod.mk.inj k1).2
              have ha2 : a₂ = a := by simpa [clusterProj] using (Prod.mk.inj k2).2
              have hb : b₁ = b₂ := by
                have h0 : iterMul n s (iterInv n s a) b₁ =
                    iterMul n s (iterInv n s a) b₂ := by simpa [fibCoord, ha1, ha2] using hf
                simpa only [iterMul_left_inv] using congrArg (iterMul n s a) h0
              subst ha1 ha2
              exact Prod.ext rfl (Prod.ext rfl hb)
            · have hb1 : b₁ = b := by simpa [clusterProj] using (Prod.mk.inj k1).2
              have hb2 : b₂ = b := by simpa [clusterProj] using (Prod.mk.inj k2).2
              have ha : a₁ = a₂ := by
                have h0 : iterMul n s (iterInv n s b) a₁ =
                    iterMul n s (iterInv n s b) a₂ := by simpa [fibCoord, hb1, hb2] using hf
                simpa only [iterMul_left_inv] using congrArg (iterMul n s b) h0
              subst hb1 hb2
              exact Prod.ext rfl (Prod.ext ha rfl)
          rcases step h1 with ⟨k1, t1⟩ | hi
          · rcases step h2 with ⟨k2, t2⟩ | hi
            · exact ⟨fibCoord q₁, fibCoord q₂, fun e => hq (finj k1 k2 e), t1, t2⟩
            · exact hi
          · exact hi
        · rintro ⟨u₁, u₂, hu, t1, t2⟩
          cases c
          · refine ⟨(false, a, iterMul n s a u₁), (false, a, iterMul n s a u₂),
              fun e => hu (by
                have := congrArg (iterMul n s (iterInv n s a)) (Prod.mk.inj (Prod.mk.inj e).2).2
                simpa only [iterMul_inv_left] using this),
              Or.inl ⟨rfl, rfl, rfl, by simpa [fibCoord, iterMul_inv_left] using t1⟩,
              Or.inl ⟨rfl, rfl, rfl, by simpa [fibCoord, iterMul_inv_left] using t2⟩⟩
          · refine ⟨(true, iterMul n s b u₁, b), (true, iterMul n s b u₂, b),
              fun e => hu (by
                have := congrArg (iterMul n s (iterInv n s b)) (Prod.mk.inj (Prod.mk.inj e).2).1
                simpa only [iterMul_inv_left] using this),
              Or.inr (Or.inl ⟨rfl, rfl, rfl, by simpa [fibCoord, iterMul_inv_left] using t1⟩),
              Or.inr (Or.inl ⟨rfl, rfl, rfl, by simpa [fibCoord, iterMul_inv_left] using t2⟩)⟩
      have hsp_next : ∀ i : Fin k,
          IsSpanningTree (iteratedDualCube n (s + 1)) (Tnext i) := fun i => by
        have hle : Tnext i ≤ iteratedDualCube n (s + 1) := by
          intro p q h
          rcases h with ⟨g1, g2, g3, gt⟩ | ⟨g1, g2, g3, gt⟩ | ⟨gc, ge, _⟩
          · left; refine ⟨g1, g2, g3, ?_⟩
            have hg := (hsp i).1 gt
            simp only [fibCoord, g1, g2, ↓reduceIte, g3] at hg
            have := (iterMul_adj n s q.2.1 _ _).2 hg
            simpa only [iterMul_left_inv] using this
          · right; left; refine ⟨g1, g2, g3, ?_⟩
            have hg := (hsp i).1 gt
            simp only [fibCoord, g1, g2, Bool.true_eq_false, ↓reduceIte, g3] at hg
            have := (iterMul_adj n s q.2.2 _ _).2 hg
            simpa only [iterMul_left_inv] using this
          · exact Or.inr (Or.inr ⟨gc, ge⟩)
        have hfib0 : ∀ (a : IterDualVert n s) {u v} (_ : (Ts i).Walk u v),
            (Tnext i).Reachable (false, a, iterMul n s a u) (false, a, iterMul n s a v) := by
          intro a u v w; induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u m v hum _ ihw =>
            exact (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl, rfl,
              by simpa [fibCoord, iterMul_inv_left] using hum⟩)).trans ihw
        have hfib1 : ∀ (b : IterDualVert n s) {u v} (_ : (Ts i).Walk u v),
            (Tnext i).Reachable (true, iterMul n s b u, b) (true, iterMul n s b v, b) := by
          intro b u v w; induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u m v hum _ ihw =>
            exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl, rfl,
              by simpa [fibCoord, iterMul_inv_left] using hum⟩))).trans ihw
        have hsame : ∀ {p q : IterDualVert n (s + 1)},
            clusterProj p = clusterProj q → (Tnext i).Reachable p q := by
          rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ hcp
          have hc : c₁ = c₂ := (Prod.mk.inj hcp).1; subst hc
          cases c₁
          · have ha : a₁ = a₂ := by simpa [clusterProj] using hcp
            subst ha
            rcases (hsp i).2.connected.preconnected
              (iterMul n s (iterInv n s a₁) b₁) (iterMul n s (iterInv n s a₁) b₂) with ⟨w⟩
            simpa only [iterMul_left_inv] using hfib0 a₁ w
          · have hb : b₁ = b₂ := by simpa [clusterProj] using hcp
            subst hb
            rcases (hsp i).2.connected.preconnected
              (iterMul n s (iterInv n s b₁) a₁) (iterMul n s (iterInv n s b₁) a₂) with ⟨w⟩
            simpa only [iterMul_left_inv] using hfib1 b₁ w
        have hwl : ∀ {k₁ k₂} (_ : (Si i).Walk k₁ k₂) (p q : IterDualVert n (s + 1)),
            clusterProj p = k₁ → clusterProj q = k₂ → (Tnext i).Reachable p q := by
          intro k₁ k₂ wS; induction wS with
          | nil => intro p q hp hq; exact hsame (hp.trans hq.symm)
          | @cons k₁ km k₂ hkm rest ihw =>
            intro p q hp hq
            have hcross : ∃ p₁ p₂ : IterDualVert n (s + 1),
                clusterProj p₁ = k₁ ∧ clusterProj p₂ = km ∧ (Tnext i).Adj p₁ p₂ := by
              rcases k₁ with ⟨c₁, x₁⟩; rcases km with ⟨c₂, x₂⟩
              have hc := ((hSsp i).1 hkm).1
              cases c₁ <;> cases c₂
              · exact (hc rfl).elim
              · exact ⟨(false, x₁, x₂), (true, x₁, x₂), rfl, rfl,
                  Or.inr (Or.inr ⟨by simp, rfl, by simpa [clusterProj] using hkm⟩)⟩
              · exact ⟨(true, x₂, x₁), (false, x₂, x₁), rfl, rfl,
                  Or.inr (Or.inr ⟨by simp, rfl, by simpa [clusterProj] using hkm⟩)⟩
              · exact (hc rfl).elim
            rcases hcross with ⟨p₁, p₂, hp₁, hp₂, hadj⟩
            exact (hsame (hp.trans hp₁.symm)).trans
              ((SimpleGraph.Adj.reachable hadj).trans (ihw p₂ q hp₂ hq))
        have hconn : (Tnext i).Connected :=
          { preconnected := fun p q => by
              rcases (hSsp i).2.connected.preconnected (clusterProj p) (clusterProj q) with ⟨wS⟩
              exact hwl wS p q rfl rfl
            nonempty := ⟨(false, iterOne n s, iterOne n s)⟩ }
        have hacyc : (Tnext i).IsAcyclic := by
          intro v p hcyc
          have cross_inj : ∀ {a₁ b₁ a₂ b₂ : IterDualVert n (s + 1)},
              (Tnext i).Adj a₁ b₁ → a₁.1 ≠ b₁.1 → (Tnext i).Adj a₂ b₂ → a₂.1 ≠ b₂.1 →
              s(clusterProj a₁, clusterProj b₁) = s(clusterProj a₂, clusterProj b₂) →
              s(a₁, b₁) = s(a₂, b₂) := by
            intro a₁ b₁ a₂ b₂ g₁ c₁ g₂ c₂ heq
            have e1 : a₁.2 = b₁.2 := by
              rcases g₁ with ⟨f1, f2, _, _⟩ | ⟨f1, f2, _, _⟩ | ⟨_, h, _⟩
              · exact (c₁ (f1.trans f2.symm)).elim
              · exact (c₁ (f1.trans f2.symm)).elim
              · exact h
            have e2 : a₂.2 = b₂.2 := by
              rcases g₂ with ⟨f1, f2, _, _⟩ | ⟨f1, f2, _, _⟩ | ⟨_, h, _⟩
              · exact (c₂ (f1.trans f2.symm)).elim
              · exact (c₂ (f1.trans f2.symm)).elim
              · exact h
            have mk_eq : ∀ {p₁ q₁ r₁ t₁ : IterDualVert n (s + 1)},
                p₁.1 ≠ q₁.1 → p₁.2 = q₁.2 → r₁.1 ≠ t₁.1 → r₁.2 = t₁.2 →
                clusterProj p₁ = clusterProj r₁ → clusterProj q₁ = clusterProj t₁ →
                p₁ = r₁ ∧ q₁ = t₁ := by
              rintro ⟨cp, ap, bp⟩ ⟨cq, _, _⟩ ⟨cr, ar, br⟩ ⟨ct, _, _⟩ cpq pq _ rt k1 k2
              rcases Prod.mk.inj pq with ⟨rfl, rfl⟩; rcases Prod.mk.inj rt with ⟨rfl, rfl⟩
              have ec1 : cp = cr := (Prod.mk.inj k1).1; have ec2 : cq = ct := (Prod.mk.inj k2).1
              subst ec1 ec2
              cases cp <;> cases cq
              · exact (cpq rfl).elim
              · have ea : ap = ar := by simpa [clusterProj] using (Prod.mk.inj k1).2
                have eb : bp = br := by simpa [clusterProj] using (Prod.mk.inj k2).2
                subst ea eb; exact ⟨rfl, rfl⟩
              · have eb : bp = br := by simpa [clusterProj] using (Prod.mk.inj k1).2
                have ea : ap = ar := by simpa [clusterProj] using (Prod.mk.inj k2).2
                subst ea eb; exact ⟨rfl, rfl⟩
              · exact (cpq rfl).elim
            rcases Sym2.eq_iff.1 heq with ⟨k1, k2⟩ | ⟨k1, k2⟩
            · rcases mk_eq c₁ e1 c₂ e2 k1 k2 with ⟨rfl, rfl⟩; rfl
            · rcases mk_eq c₁ e1 c₂.symm e2.symm k1 k2 with ⟨rfl, rfl⟩; exact Sym2.eq_swap
          have proj : ∀ {x y} (w : (Tnext i).Walk x y), w.edges.Nodup →
              ∃ wS : (Si i).Walk (clusterProj x) (clusterProj y), wS.edges.Nodup ∧
                (∀ e ∈ wS.edges, ∃ p₁ p₂, s(p₁, p₂) ∈ w.edges ∧ (Tnext i).Adj p₁ p₂ ∧
                  p₁.1 ≠ p₂.1 ∧ e = s(clusterProj p₁, clusterProj p₂)) ∧
                (wS.length = 0 → ∀ z ∈ w.support, clusterProj z = clusterProj x) := by
            intro x y w hnd; induction w with
            | nil =>
              exact ⟨SimpleGraph.Walk.nil, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
                fun _ z hz => by rw [List.mem_singleton.1 hz]⟩
            | @cons x m y hxm rest ihr =>
              rcases List.nodup_cons.1 hnd with ⟨hnot, hndr⟩
              rcases ihr hndr with ⟨wS, hwSnd, hpre, hz0⟩
              have same_step : clusterProj m = clusterProj x →
                  ∃ q' : (Si i).Walk (clusterProj x) (clusterProj y), q'.edges.Nodup ∧
                    (∀ e ∈ q'.edges, ∃ p₁ p₂,
                      s(p₁, p₂) ∈ (SimpleGraph.Walk.cons hxm rest).edges ∧
                      (Tnext i).Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧
                      e = s(clusterProj p₁, clusterProj p₂)) ∧
                    (q'.length = 0 → ∀ z ∈ (SimpleGraph.Walk.cons hxm rest).support,
                      clusterProj z = clusterProj x) := fun hcp => by
                have htr : ∀ {km} (q : (Si i).Walk km (clusterProj y)), km = clusterProj x →
                    q.edges.Nodup → (∀ e ∈ q.edges, ∃ p₁ p₂, s(p₁, p₂) ∈ rest.edges ∧
                      (Tnext i).Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧
                      e = s(clusterProj p₁, clusterProj p₂)) →
                    (q.length = 0 → ∀ z ∈ rest.support, clusterProj z = km) →
                    ∃ q' : (Si i).Walk (clusterProj x) (clusterProj y), q'.edges.Nodup ∧
                      (∀ e ∈ q'.edges, ∃ p₁ p₂,
                        s(p₁, p₂) ∈ (SimpleGraph.Walk.cons hxm rest).edges ∧
                        (Tnext i).Adj p₁ p₂ ∧ p₁.1 ≠ p₂.1 ∧
                        e = s(clusterProj p₁, clusterProj p₂)) ∧
                      (q'.length = 0 → ∀ z ∈ (SimpleGraph.Walk.cons hxm rest).support,
                        clusterProj z = clusterProj x) := by
                  rintro _ q rfl qnd qpre qz
                  refine ⟨q, qnd, fun e he' => ?_, fun h0 z hz => ?_⟩
                  · rcases qpre e he' with ⟨p₁, p₂, hm, ha, hpc, hee⟩
                    exact ⟨p₁, p₂, List.mem_cons_of_mem _ hm, ha, hpc, hee⟩
                  · rw [SimpleGraph.Walk.support_cons] at hz
                    rcases List.mem_cons.1 hz with rfl | h
                    · rfl
                    · exact qz h0 z h
                exact htr wS hcp hwSnd hpre hz0
              rcases hxm with ⟨g1, g2, g3, _⟩ | ⟨g1, g2, g3, _⟩ | ⟨hc, he, hsk⟩
              · exact same_step (by simp [clusterProj, g1, g2, g3])
              · exact same_step (by simp [clusterProj, g1, g2, g3])
              · refine ⟨SimpleGraph.Walk.cons hsk wS, List.nodup_cons.2 ⟨?_, hwSnd⟩,
                  fun e he' => ?_, fun h0 => by simp [SimpleGraph.Walk.length_cons] at h0⟩
                · intro hm
                  rcases hpre _ hm with ⟨p₁, p₂, hmr, ha, hpc, hee⟩
                  change s(x, m) ∉ rest.edges at hnot
                  exact hnot (cross_inj (Or.inr (Or.inr ⟨hc, he, hsk⟩)) hc ha hpc hee ▸ hmr)
                · rcases List.mem_cons.1 he' with rfl | htl
                  · exact ⟨x, m, List.mem_cons_self, Or.inr (Or.inr ⟨hc, he, hsk⟩), hc, rfl⟩
                  · rcases hpre e htl with ⟨p₁, p₂, hmr, ha, hpc, hee⟩
                    exact ⟨p₁, p₂, List.mem_cons_of_mem _ hmr, ha, hpc, hee⟩
          rcases proj p hcyc.edges_nodup with ⟨wS, hwSnd, _, hz0⟩
          by_cases hl0 : wS.length = 0
          · have hall := hz0 hl0
            have fw : ∀ {x y} (w : (Tnext i).Walk x y),
                (∀ z ∈ w.support, clusterProj z = clusterProj v) →
                ∃ wT : (Ts i).Walk (fibCoord x) (fibCoord y),
                  wT.length = w.length ∧ wT.support = w.support.map fibCoord := by
              intro x y w hw; induction w with
              | nil => exact ⟨SimpleGraph.Walk.nil, rfl, by simp⟩
              | @cons x m y hxm rest ihr =>
                have hx := hw x (by simp [SimpleGraph.Walk.support_cons])
                have hm := hw m (by simp [SimpleGraph.Walk.support_cons])
                have ht : (Ts i).Adj (fibCoord x) (fibCoord m) := by
                  rcases hxm with ⟨_, _, _, gt⟩ | ⟨_, _, _, gt⟩ | ⟨hc, _, _⟩
                  · exact gt
                  · exact gt
                  · exact (hc ((Prod.mk.inj hx).1.trans (Prod.mk.inj hm).1.symm)).elim
                rcases ihr (fun z hz => hw z (by simp [SimpleGraph.Walk.support_cons, hz]))
                  with ⟨wT, hwl', hws⟩
                exact ⟨SimpleGraph.Walk.cons ht wT, by simp [hwl'],
                  by simp [SimpleGraph.Walk.support_cons, hws]⟩
            rcases fw p hall with ⟨wT, hwl', hws⟩
            have finj : ∀ {a b : IterDualVert n (s + 1)},
                clusterProj a = clusterProj v → clusterProj b = clusterProj v →
                fibCoord a = fibCoord b → a = b := by
              rintro ⟨ca, aa, ba⟩ ⟨cb, ab, bb⟩ ha hb hf
              rcases v with ⟨cv, av, bv⟩
              have eca : ca = cv := (Prod.mk.inj ha).1
              have ecb : cb = cv := (Prod.mk.inj hb).1
              cases cv <;> subst eca ecb
              · have ea1 : aa = av := by simpa [clusterProj] using (Prod.mk.inj ha).2
                have ea2 : ab = av := by simpa [clusterProj] using (Prod.mk.inj hb).2
                have eb : ba = bb := by
                  have h0 : iterMul n s (iterInv n s av) ba =
                      iterMul n s (iterInv n s av) bb := by simpa [fibCoord, ea1, ea2] using hf
                  simpa only [iterMul_left_inv] using congrArg (iterMul n s av) h0
                subst ea1 ea2
                exact Prod.ext rfl (Prod.ext rfl eb)
              · have eb1 : ba = bv := by simpa [clusterProj] using (Prod.mk.inj ha).2
                have eb2 : bb = bv := by simpa [clusterProj] using (Prod.mk.inj hb).2
                have ea : aa = ab := by
                  have h0 : iterMul n s (iterInv n s bv) aa =
                      iterMul n s (iterInv n s bv) ab := by simpa [fibCoord, eb1, eb2] using hf
                  simpa only [iterMul_left_inv] using congrArg (iterMul n s bv) h0
                subst eb1 eb2
                exact Prod.ext rfl (Prod.ext ea rfl)
            have hndT : wT.support.tail.Nodup := by
              rw [hws, ← List.map_tail]
              have aux : ∀ l : List (IterDualVert n (s + 1)), l.Nodup →
                  (∀ z ∈ l, clusterProj z = clusterProj v) → (l.map fibCoord).Nodup := by
                intro l hl hcl; induction l with
                | nil => exact List.nodup_nil
                | cons a tl ihl =>
                  rcases List.nodup_cons.1 hl with ⟨ha, htl⟩
                  refine List.nodup_cons.2 ⟨fun hm => ?_,
                    ihl htl fun z hz => hcl z (List.mem_cons_of_mem a hz)⟩
                  rcases List.mem_map.1 hm with ⟨b, hb, hbf⟩
                  exact ha (finj (hcl a List.mem_cons_self)
                    (hcl b (List.mem_cons_of_mem a hb)) hbf.symm ▸ hb)
              exact aux p.support.tail hcyc.support_nodup
                fun z hz => hall z (List.mem_of_mem_tail hz)
            have hl3 : 3 ≤ wT.length := by have := hcyc.three_le_length; omega
            exact (hsp i).2.isAcyclic wT (isCycle_of_support_nodup hl3 hndT)
          · exact not_closed_trail_of_isAcyclic (hSsp i).2.isAcyclic wS hwSnd
              (fun hn => hl0 (SimpleGraph.Walk.length_eq_zero_iff.2 hn))
        exact ⟨hle, ⟨hconn, hacyc⟩⟩
      refine ⟨Tnext, (hasunuma_cist_iff _ Tnext).2 ⟨hsp_next, ?_, ?_⟩, hint_next⟩
      · intro i j hij; rw [SimpleGraph.disjoint_left]; intro p q hi hj
        rcases hi with ⟨p0, q0, _, ti⟩ | ⟨p1, q1, _, ti⟩ | ⟨hc, he, si⟩
        · rcases hj with ⟨_, _, _, tj⟩ | ⟨f1, _, _, _⟩ | ⟨fc, _, _⟩
          · exact (hedg hij).le_bot ⟨ti, tj⟩
          · exact Bool.false_ne_true (p0.symm.trans f1)
          · exact fc (p0.trans q0.symm)
        · rcases hj with ⟨f0, _, _, _⟩ | ⟨_, _, _, tj⟩ | ⟨fc, _, _⟩
          · exact Bool.false_ne_true (f0.symm.trans p1)
          · exact (hedg hij).le_bot ⟨ti, tj⟩
          · exact fc (p1.trans q1.symm)
        · rcases hj with ⟨f0, g0, _, _⟩ | ⟨f1, g1, _, _⟩ | ⟨_, _, sj⟩
          · exact hc (f0.trans g0.symm)
          · exact hc (f1.trans g1.symm)
          · have gi := ((hSsp i).1 si).2
            have gj := ((hSsp j).1 sj).2
            have h0_int := ((hasunuma_cist_iff _ T₀).1 hT₀).2.2
            exact h0_int hij _ ⟨gi, gj⟩
      · intro i j hij p ⟨gi, gj⟩
        exact ((hasunuma_cist_iff _ T₀).1 hT₀).2.2 hij _
          ⟨(hint_next i p).1 gi, (hint_next j p).1 gj⟩
  rcases hind t with ⟨Tt, hTt, _⟩
  exact ⟨Tt, hTt⟩

private def isClassBit (m : ℕ) (u : Fin (2 * m - 1) → Bool) : Bool :=
  if h : 0 < 2 * m - 1 then u ⟨2 * m - 2, by omega⟩ else false

private def fourCopyEmbed (m : ℕ) (a b : Bool) (u : Fin (2 * m - 1) → Bool) :
    Fin (2 * (m + 1) - 1) → Bool :=
  fun p =>
    if h1 : p.1 + 1 < m then u ⟨p.1, by omega⟩
    else if p.1 + 1 = m then b
    else if h2 : p.1 + 1 < 2 * m then u ⟨p.1 - 1, by omega⟩
    else if p.1 + 1 = 2 * m then a
    else if h3 : 0 < 2 * m - 1 then u ⟨2 * m - 2, by omega⟩ else false

private def fourCopyEquiv {m : ℕ} (hm : 1 ≤ m) :
    (Bool × Bool × (Fin (2 * m - 1) → Bool)) ≃ (Fin (2 * (m + 1) - 1) → Bool) where
  toFun := fun ⟨a, b, u⟩ => fourCopyEmbed m a b u
  invFun := fun w =>
    (w ⟨2 * m - 1, by omega⟩,
     w ⟨m - 1, by omega⟩,
     fun q =>
       if q.1 + 1 < m then w ⟨q.1, by omega⟩
       else if q.1 + 1 < 2 * m - 1 then w ⟨q.1 + 1, by omega⟩
       else w ⟨2 * m, by omega⟩)
  left_inv := fun ⟨a, b, u⟩ => by
    have ha : fourCopyEmbed m a b u ⟨2 * m - 1, by omega⟩ = a := by
      have h1 : ¬ (2 * m - 1 + 1 < m) := by omega
      have h2 : ¬ (2 * m - 1 + 1 = m) := by omega
      have h3 : ¬ (2 * m - 1 + 1 < 2 * m) := by omega
      have h4 : 2 * m - 1 + 1 = 2 * m := by omega
      dsimp [fourCopyEmbed]
      rw [dif_neg h1, if_neg h2, dif_neg h3, if_pos h4]
    have hb : fourCopyEmbed m a b u ⟨m - 1, by omega⟩ = b := by
      dsimp [fourCopyEmbed]; rw [dif_neg (by omega), if_pos (by omega)]
    have hu : (fun q : Fin (2 * m - 1) =>
        if q.1 + 1 < m then fourCopyEmbed m a b u ⟨q.1, by omega⟩
        else if q.1 + 1 < 2 * m - 1 then fourCopyEmbed m a b u ⟨q.1 + 1, by omega⟩
        else fourCopyEmbed m a b u ⟨2 * m, by omega⟩) = u := by
      funext q
      by_cases g1 : q.1 + 1 < m
      · simp [g1, fourCopyEmbed]
      · rw [if_neg g1]
        by_cases g2 : q.1 + 1 < 2 * m - 1
        · rw [if_pos g2]; dsimp [fourCopyEmbed]
          rw [dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · rw [if_neg g2]; dsimp [fourCopyEmbed]
          rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega),
            dif_pos (by omega)]
          congr 1; exact Fin.ext (by have := q.2; dsimp; omega)
    exact Prod.ext ha (Prod.ext hb hu)
  right_inv := fun w => by
    funext p; dsimp [fourCopyEmbed]
    by_cases g1 : p.1 + 1 < m
    · rw [dif_pos g1, if_pos g1]
    · rw [dif_neg g1]
      by_cases g2 : p.1 + 1 = m
      · rw [if_pos g2]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [if_neg g2]
        by_cases g3 : p.1 + 1 < 2 * m
        · rw [dif_pos g3, if_neg (by omega), if_pos (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dif_neg g3]
          by_cases g4 : p.1 + 1 = 2 * m
          · rw [if_pos g4]; exact congrArg w (Fin.ext (by dsimp; omega))
          · rw [if_neg g4, dif_pos (by omega), if_neg (by omega), if_neg (by omega)]
            exact congrArg w (Fin.ext (by have := p.2; dsimp; omega))

private lemma fourCopyEmbed_adj {m : ℕ} (hm : 1 ≤ m) :
    (∀ (a b : Bool) {u v : Fin (2 * m - 1) → Bool}, (dualCube m).Adj u v →
      (dualCube (m + 1)).Adj (fourCopyEmbed m a b u) (fourCopyEmbed m a b v)) ∧
    (∀ (a b : Bool) (u : Fin (2 * m - 1) → Bool), isClassBit m u = false →
      (dualCube (m + 1)).Adj (fourCopyEmbed m a b u) (fourCopyEmbed m a (!b) u)) ∧
    (∀ (a b : Bool) (u : Fin (2 * m - 1) → Bool), isClassBit m u = true →
      (dualCube (m + 1)).Adj (fourCopyEmbed m a b u) (fourCopyEmbed m (!a) b u)) := by
  have hcls : ∀ (a b : Bool) (u : Fin (2 * m - 1) → Bool) (c : Fin (2 * (m + 1) - 1)),
      c.1 + 1 = 2 * (m + 1) - 1 → fourCopyEmbed m a b u c = isClassBit m u := by
    intro a b u c hc
    dsimp [fourCopyEmbed, isClassBit]
    rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro a b u v ⟨p, hp, hq, hcase⟩
    have hpos : 0 < 2 * m - 1 := by omega
    rcases hcase with ⟨h1, h0⟩ | ⟨h1, h2, h0⟩ | h3
    · refine ⟨⟨p.1, by omega⟩, by simpa [fourCopyEmbed, h1] using hp, fun r hr => ?_,
        Or.inl ⟨by dsimp; omega, fun c hc => ?_⟩⟩
      · dsimp [fourCopyEmbed]
        split_ifs with g1 g2 g3 g4
        · exact hq ⟨r.1, by omega⟩ (fun e => hr (Fin.ext (by
            have : r.1 = p.1 := congrArg Fin.val e; dsimp; omega)))
        · rfl
        · exact hq ⟨r.1 - 1, by omega⟩ (fun e => by
            have := congrArg Fin.val e; dsimp at this; omega)
        · rfl
        · exact hq ⟨2 * m - 2, by omega⟩ (fun e => by
            have := congrArg Fin.val e; dsimp at this; omega)
      · rw [hcls a b u c hc, hcls a b v c hc]
        simpa [isClassBit, hpos] using h0 ⟨2 * m - 2, by omega⟩ (by dsimp; omega)
    · refine ⟨⟨p.1 + 1, by omega⟩, ?_, fun r hr => ?_,
        Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, fun c hc => ?_⟩)⟩
      · have c1 : ¬ (p.1 + 1 + 1 < m) := by omega
        have c2 : ¬ (p.1 + 1 + 1 = m) := by omega
        have c3 : p.1 + 1 + 1 < 2 * m := by omega
        dsimp [fourCopyEmbed]
        rw [dif_neg c1, if_neg c2, if_pos c3, dif_neg c1, if_neg c2, if_pos c3]
        simpa using hp
      · dsimp [fourCopyEmbed]
        split_ifs with g1 g2 g3 g4
        · exact hq ⟨r.1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        · rfl
        · exact hq ⟨r.1 - 1, by omega⟩
            (fun e => hr (Fin.ext (by have := congrArg Fin.val e; dsimp at this ⊢; omega)))
        · rfl
        · exact hq ⟨2 * m - 2, by omega⟩ (fun e => by
            have := congrArg Fin.val e; dsimp at this; omega)
      · rw [hcls a b u c hc, hcls a b v c hc]
        simpa [isClassBit, hpos] using h0 ⟨2 * m - 2, by omega⟩ (by dsimp; omega)
    · refine ⟨⟨2 * m, by omega⟩, ?_, fun r hr => ?_, Or.inr (Or.inr (by dsimp; omega))⟩
      · have hpe : p = ⟨2 * m - 2, by omega⟩ := Fin.ext (by have := p.2; dsimp; omega)
        rw [hpe] at hp
        rw [hcls a b u _ (by dsimp; omega), hcls a b v _ (by dsimp; omega)]
        simpa [isClassBit, hpos] using hp
      · have hne_top : r.1 ≠ 2 * m := fun e => hr (Fin.ext e)
        have hlt_top : r.1 < 2 * m := by have := r.2; omega
        dsimp [fourCopyEmbed]
        split_ifs with g1 g2 g3 g4
        · exact hq ⟨r.1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        · rfl
        · exact hq ⟨r.1 - 1, by omega⟩ (fun e => by
            have := congrArg Fin.val e; dsimp at this; omega)
        · rfl
        · exfalso; omega
  · intro a b u hu
    refine ⟨⟨m - 1, by omega⟩, ?_, fun r hr => ?_,
      Or.inl ⟨by dsimp; omega, fun c hc => ⟨(hcls a b u c hc).trans hu,
        (hcls a (!b) u c hc).trans hu⟩⟩⟩
    · dsimp [fourCopyEmbed]
      rw [dif_neg (by omega), if_pos (by omega), dif_neg (by omega), if_pos (by omega)]
      cases b <;> simp
    · have hne : r.1 + 1 ≠ m := fun e => hr (Fin.ext (by dsimp; omega))
      dsimp [fourCopyEmbed]; split_ifs <;> rfl
  · intro a b u hu
    refine ⟨⟨2 * m - 1, by omega⟩, ?_, fun r hr => ?_,
      Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega,
        fun c hc => ⟨(hcls a b u c hc).trans hu, (hcls (!a) b u c hc).trans hu⟩⟩)⟩
    · dsimp [fourCopyEmbed]
      rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos (by omega),
        dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos (by omega)]
      cases a <;> simp
    · have hne : r.1 + 1 ≠ 2 * m := fun e => hr (Fin.ext (by dsimp; omega))
      dsimp [fourCopyEmbed]; split_ifs <;> rfl

private lemma dualCube_cist_internal_cross_edge {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {T : Fin k → SimpleGraph (Fin (2 * m - 1) → Bool)} (hT : IsCISTFamily (dualCube m) T)
    (i : Fin k) :
    ∃ v₀ v₁ : Fin (2 * m - 1) → Bool,
      isClassBit m v₀ = false ∧ isClassBit m v₁ = true ∧
      IsInternalVertex (T i) v₀ ∧ IsInternalVertex (T i) v₁ ∧ (T i).Adj v₀ v₁ := by
  rcases (hasunuma_cist_iff (dualCube m) T).1 hT with ⟨hsp, _, hint⟩
  have h3 : ∃ a b c : Fin (2 * m - 1) → Bool, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    hypercube_three_distinct (by omega)
  obtain ⟨j, hij⟩ : ∃ j : Fin k, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun e => by
    have : (0 : ℕ) = 1 := (congrArg Fin.val h0).symm.trans (congrArg Fin.val e); omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases tree_core_properties (hsp i) h3 with ⟨_, _, hdom_i⟩
  rcases tree_core_properties (hsp j) h3 with ⟨hnej, _, _⟩
  rcases hnej with ⟨wj, hwj⟩
  have hcross_unique : ∀ {x y : Fin (2 * m - 1) → Bool},
      (dualCube m).Adj x y → isClassBit m x ≠ isClassBit m y →
      y = bitFlip x ⟨2 * m - 2, by omega⟩ := by
    intro x y ⟨p, hp, hq, _⟩ hne
    have hpe : p = ⟨2 * m - 2, by omega⟩ := by
      by_contra hnp
      have := hq ⟨2 * m - 2, by omega⟩ (Ne.symm hnp)
      have hpos : 0 < 2 * m - 1 := by omega
      exact hne (by simpa [isClassBit, hpos] using this)
    subst hpe
    funext r
    by_cases hr : r = ⟨2 * m - 2, by omega⟩
    · subst hr; simp only [bitFlip, ↓reduceIte]; revert hp
      cases x _ <;> cases y _ <;> simp
    · simp [bitFlip, hr, (hq r hr).symm]
  have hboth : (∃ u, IsInternalVertex (T i) u ∧ isClassBit m u = false) ∧
      (∃ u, IsInternalVertex (T i) u ∧ isClassBit m u = true) := by
    have hpos : 0 < 2 * m - 1 := by omega
    have hnot_sub : ∀ b : Bool,
        ¬ (∀ u, IsInternalVertex (T i) u → isClassBit m u = !b) := by
      intro b hall
      have hfull : ∀ x : Fin (2 * m - 1) → Bool, isClassBit m x = !b →
        IsInternalVertex (T i) x := by
        intro x hx
        let y := bitFlip x ⟨2 * m - 2, by omega⟩
        have hyb : isClassBit m y = b := by
          have hx' : x ⟨2 * m - 2, by omega⟩ = !b := by simpa [isClassBit, hpos] using hx
          simp [isClassBit, hpos, y, bitFlip, hx']
        have hynot : ¬ IsInternalVertex (T i) y := fun hy => by
          have := (hall y hy).symm.trans hyb; cases b <;> simp at this
        rcases hdom_i y hynot with ⟨u, huI, hyu⟩
        have huq := hcross_unique ((hsp i).1 hyu) (by rw [hyb, hall u huI]; cases b <;> simp)
        have hux : u = x := by
          rw [huq]; funext r; dsimp [y, bitFlip]
          by_cases hr : r = ⟨2 * m - 2, by omega⟩ <;> simp [hr]
        exact hux ▸ huI
      by_cases hwjb : isClassBit m wj = !b
      · exact hint hij wj ⟨hfull wj hwjb, hwj⟩
      · -- Then `wj` has class `b`, and for EVERY neighbor of `wj` in `T j`: since `wj` is internal
        -- in `T j`, it has `≥ 2` neighbors in `dualCube m`, only `1` of which crosses to `!b`;
        -- more directly, every `y` of class `b` has unique `(T i)`-edge `{y, flip y}`, so `(T j)`
        -- can use NO cross-edge at all, disconnecting class `false` from class `true`!
        let x₀ : Fin (2 * m - 1) → Bool := fun _ => false
        let x₁ : Fin (2 * m - 1) → Bool := fun _ => true
        rcases ((hsp j).2.connected.preconnected x₀ x₁).exists_isPath with ⟨p, _⟩
        have find_cross : ∀ {u v : Fin (2 * m - 1) → Bool} (w : (T j).Walk u v),
            isClassBit m u ≠ isClassBit m v →
            ∃ y : Fin (2 * m - 1) → Bool, isClassBit m y = b ∧
              (T j).Adj y (bitFlip y ⟨2 * m - 2, by omega⟩) := by
          intro u v w; induction w with
          | nil => intro h; exact (h rfl).elim
          | @cons u z v huz rest ih =>
            intro hne
            by_cases huz_c : isClassBit m u = isClassBit m z
            · exact ih (huz_c ▸ hne)
            · have hzq := hcross_unique ((hsp j).1 huz) huz_c
              by_cases hub : isClassBit m u = b
              · exact ⟨u, hub, hzq ▸ huz⟩
              · have hzb : isClassBit m z = b := by
                  revert huz_c hub; cases isClassBit m u <;> cases isClassBit m z <;>
                    cases b <;> simp
                have huq := hcross_unique ((hsp j).1 huz.symm) (Ne.symm huz_c)
                exact ⟨z, hzb, huq ▸ huz.symm⟩
        rcases find_cross p (by simp [isClassBit, hpos, x₀, x₁]) with ⟨y, hyb, hTj⟩
        have hynot : ¬ IsInternalVertex (T i) y := fun hy => by
          have := (hall y hy).symm.trans hyb; cases b <;> simp at this
        rcases hdom_i y hynot with ⟨u, huI, hTi⟩
        have huq := hcross_unique ((hsp i).1 hTi) (by rw [hyb, hall u huI]; cases b <;> simp)
        rcases (hasunuma_cist_iff (dualCube m) T).1 hT with ⟨_, hedg, _⟩
        exact (hedg hij).le_bot ⟨by rwa [← huq], hTj⟩
    refine ⟨Classical.byContradiction fun h0 => hnot_sub false fun u hu => ?_,
            Classical.byContradiction fun h1 => hnot_sub true fun u hu => ?_⟩
    · cases hc : isClassBit m u <;> first | rfl | exact (h0 ⟨u, hu, hc⟩).elim
    · cases hc : isClassBit m u <;> first | rfl | exact (h1 ⟨u, hu, hc⟩).elim
  rcases hboth with ⟨⟨u₀, hu₀, hc₀⟩, ⟨u₁, hu₁, hc₁⟩⟩
  rcases ((hsp i).2.connected.preconnected u₀ u₁).exists_isPath with ⟨p, hp⟩
  have hall_int : ∀ w ∈ p.support, IsInternalVertex (T i) w := fun w hw => by
    by_cases h0 : w = u₀
    · exact h0 ▸ hu₀
    · by_cases h1 : w = u₁
      · exact h1 ▸ hu₁
      · exact isInternalVertex_of_mem_path_interior hp hw h0 h1
  have scan : ∀ {a b : Fin (2 * m - 1) → Bool} (w : (T i).Walk a b),
      (∀ z ∈ w.support, IsInternalVertex (T i) z) →
      isClassBit m a = false → isClassBit m b = true →
      ∃ v₀ v₁, isClassBit m v₀ = false ∧ isClassBit m v₁ = true ∧
        IsInternalVertex (T i) v₀ ∧ IsInternalVertex (T i) v₁ ∧ (T i).Adj v₀ v₁ := by
    intro a b w; induction w with
    | nil => intro _ h0 h1; exact (Bool.false_ne_true (h0.symm.trans h1)).elim
    | @cons a z b haz rest ih =>
      intro hintw ha hb
      cases hz : isClassBit m z
      · exact ih (fun x hx => hintw x (by simp [SimpleGraph.Walk.support_cons, hx])) hz hb
      · exact ⟨a, z, ha, hz,
          hintw a (by simp [SimpleGraph.Walk.support_cons]),
          hintw z (by simp [SimpleGraph.Walk.support_cons]), haz⟩
  exact scan p hall_int hc₀ hc₁

private def fourCopyTreeStep (m : ℕ) (T : SimpleGraph (Fin (2 * m - 1) → Bool))
    (v₀ v₁ : Fin (2 * m - 1) → Bool) (mode : Bool) :
    SimpleGraph (Bool × Bool × (Fin (2 * m - 1) → Bool)) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ T.Adj p.2.2 q.2.2) ∨
    (p.1 = q.1 ∧ p.2.1 ≠ q.2.1 ∧ p.2.2 = v₀ ∧ q.2.2 = v₀ ∧
      (mode = false ∨ p.1 = false)) ∨
    (p.1 ≠ q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = v₁ ∧ q.2.2 = v₁ ∧
      (if mode = false then p.2.1 = false else True))
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h4, h3, h5.imp_right fun hp => h1 ▸ hp⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h4, h3, by rwa [← h2]⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, h3⟩ | ⟨_, h2, _, _, _⟩ | ⟨h1, _, _, _, _⟩
    · exact T.ne_of_adj h3 rfl
    · exact h2 rfl
    · exact h1 rfl⟩

private lemma fourCopyTreeStep_spec {m : ℕ} (hm : 1 ≤ m)
    {T : SimpleGraph (Fin (2 * m - 1) → Bool)} (hT : IsSpanningTree (dualCube m) T)
    {v₀ v₁ : Fin (2 * m - 1) → Bool} (hc₀ : isClassBit m v₀ = false)
    (hc₁ : isClassBit m v₁ = true) (hi₀ : IsInternalVertex T v₀) (hi₁ : IsInternalVertex T v₁)
    (hadj₀₁ : T.Adj v₀ v₁) {e₀ e₁ : ℕ}
    (he₀ : ∀ x, ∃ w : T.Walk x v₀, w.length ≤ e₀)
    (he₁ : ∀ x, ∃ w : T.Walk x v₁, w.length ≤ e₁) (mode : Bool) :
    let e := fourCopyEquiv hm
    let Tm := fourCopyTreeStep m T v₀ v₁ mode
    let T' : SimpleGraph (Fin (2 * (m + 1) - 1) → Bool) := SimpleGraph.comap e.symm Tm
    let a₀ : Bool := if mode = false then true else false
    let b₀ : Bool := if mode = false then false else true
    let v₀' := fourCopyEmbed m a₀ b₀ v₀
    let v₁' := fourCopyEmbed m a₀ b₀ v₁
    IsSpanningTree (dualCube (m + 1)) T' ∧
    (∀ w, IsInternalVertex T' w ↔ IsInternalVertex T (e.symm w).2.2) ∧
    isClassBit (m + 1) v₀' = false ∧ isClassBit (m + 1) v₁' = true ∧
    IsInternalVertex T' v₀' ∧ IsInternalVertex T' v₁' ∧ T'.Adj v₀' v₁' ∧
    (if mode = false then
      (∀ w, ∃ p : T'.Walk w v₀', p.length ≤ max (e₀ + 4) (e₁ + 2)) ∧
      (∀ w, ∃ p : T'.Walk w v₁', p.length ≤ max (e₀ + 3) (e₁ + 1)) ∧
      HasDiameterAtMost T' (max (2 * e₀ + 5) (max (e₀ + e₁ + 3) (2 * e₁ + 1)))
     else
      (∀ w, ∃ p : T'.Walk w v₀', p.length ≤ max (e₀ + 1) (e₁ + 3)) ∧
      (∀ w, ∃ p : T'.Walk w v₁', p.length ≤ max (e₀ + 2) (e₁ + 4)) ∧
      HasDiameterAtMost T' (max (2 * e₁ + 5) (max (e₀ + e₁ + 3) (2 * e₀ + 1)))) := by
  let e := fourCopyEquiv hm
  let Tm := fourCopyTreeStep m T v₀ v₁ mode
  let T' : SimpleGraph (Fin (2 * (m + 1) - 1) → Bool) := SimpleGraph.comap e.symm Tm
  rcases fourCopyEmbed_adj hm with ⟨hadj_in, hadj_c0, hadj_c1⟩
  have hle : T' ≤ dualCube (m + 1) := by
    intro x y h
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    change Tm.Adj (e.symm x) (e.symm y) at h
    generalize e.symm x = px at hx h; generalize e.symm y = py at hy h
    rcases px with ⟨ax, bx, ux⟩; rcases py with ⟨ay, by', uy⟩
    rw [← hx, ← hy]
    rcases h with ⟨h1, h2, ht⟩ | ⟨h1, hnb, h2, h3, _⟩ | ⟨hna, h1, h2, h3, _⟩
    · dsimp at h1 h2 ht; subst h1 h2; exact hadj_in ax bx (hT.1 ht)
    · dsimp at h1 hnb h2 h3; rw [← h1, h2, h3]
      have hby : by' = !bx := by revert hnb; cases bx <;> cases by' <;> simp
      subst hby; exact hadj_c0 ax bx v₀ hc₀
    · dsimp at hna h1 h2 h3; rw [← h1, h2, h3]
      have hay : ay = !ax := by revert hna; cases ax <;> cases ay <;> simp
      subst hay; exact hadj_c1 ax bx v₁ hc₁
  -- `Q_2`-path tree `Q` on `Bool × Bool`: for `mode = false`,
  -- `(false, true) - (false, false) - (true, false) - (true, true)`;
  -- for `mode = true`, `(true, false) - (false, false) - (false, true) - (true, true)`.
  have hcopy_walk : ∀ (a b : Bool) {u v : Fin (2 * m - 1) → Bool} (w : T.Walk u v),
      ∃ w' : Tm.Walk (a, b, u) (a, b, v), w'.length = w.length := by
    intro a b u v w; induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u z v huz _ ih =>
      rcases ih with ⟨w', hw'⟩
      have hadj : Tm.Adj (a, b, u) (a, b, z) := Or.inl ⟨rfl, rfl, huz⟩
      exact ⟨SimpleGraph.Walk.cons hadj w', by simp [hw']⟩
  have hecc_mode0 : mode = false →
      (∀ p : Bool × Bool × (Fin (2 * m - 1) → Bool),
        (∃ w : Tm.Walk p (true, false, v₀), w.length ≤ max (e₀ + 4) (e₁ + 2)) ∧
        (∃ w : Tm.Walk p (true, false, v₁), w.length ≤ max (e₀ + 3) (e₁ + 1))) ∧
      HasDiameterAtMost Tm (max (2 * e₀ + 5) (max (e₀ + e₁ + 3) (2 * e₁ + 1))) := by
    intro hm0
    have e_01_00 : Tm.Adj (false, true, v₀) (false, false, v₀) :=
      Or.inr (Or.inl ⟨rfl, by simp, rfl, rfl, Or.inl hm0⟩)
    have e_00_10 : Tm.Adj (false, false, v₁) (true, false, v₁) :=
      Or.inr (Or.inr ⟨by simp, rfl, rfl, rfl, by simp [hm0]⟩)
    have e_11_10 : Tm.Adj (true, true, v₀) (true, false, v₀) :=
      Or.inr (Or.inl ⟨rfl, by simp, rfl, rfl, Or.inl hm0⟩)
    have e_v01 : ∀ a b, Tm.Adj (a, b, v₀) (a, b, v₁) :=
      fun a b => Or.inl ⟨rfl, rfl, hadj₀₁⟩
    have to10 : ∀ p : Bool × Bool × (Fin (2 * m - 1) → Bool),
        (∃ w : Tm.Walk p (true, false, v₀),
          w.length ≤ match p.1, p.2.1 with
            | true, false => e₀ | true, true => e₀ + 1
            | false, false => e₁ + 2 | false, true => e₀ + 4) ∧
        (∃ w : Tm.Walk p (true, false, v₁),
          w.length ≤ match p.1, p.2.1 with
            | true, false => e₁ | true, true => e₀ + 2
            | false, false => e₁ + 1 | false, true => e₀ + 3) := by
      rintro ⟨a, b, u⟩
      rcases he₀ u with ⟨w₀, hw₀⟩; rcases he₁ u with ⟨w₁, hw₁⟩
      rcases hcopy_walk a b w₀ with ⟨c₀, hc₀⟩
      rcases hcopy_walk a b w₁ with ⟨c₁, hc₁⟩
      cases a <;> cases b
      · let p1 : Tm.Walk (false, false, u) (true, false, v₁) :=
          c₁.append (SimpleGraph.Walk.cons e_00_10 SimpleGraph.Walk.nil)
        let p0 := p1.append (SimpleGraph.Walk.cons (e_v01 true false).symm SimpleGraph.Walk.nil)
        exact ⟨⟨p0, by dsimp; simp [p0, p1, hc₁]; omega⟩, ⟨p1, by dsimp; simp [p1, hc₁]; omega⟩⟩
      · let p1 : Tm.Walk (false, true, u) (true, false, v₁) :=
          c₀.append (SimpleGraph.Walk.cons e_01_00
            (SimpleGraph.Walk.cons (e_v01 false false)
              (SimpleGraph.Walk.cons e_00_10 SimpleGraph.Walk.nil)))
        let p0 := p1.append (SimpleGraph.Walk.cons (e_v01 true false).symm SimpleGraph.Walk.nil)
        exact ⟨⟨p0, by dsimp; simp [p0, p1, hc₀]; omega⟩, ⟨p1, by dsimp; simp [p1, hc₀]; omega⟩⟩
      · exact ⟨⟨c₀, by dsimp; omega⟩, ⟨c₁, by dsimp; omega⟩⟩
      · let p0 : Tm.Walk (true, true, u) (true, false, v₀) :=
          c₀.append (SimpleGraph.Walk.cons e_11_10 SimpleGraph.Walk.nil)
        let p1 := p0.append (SimpleGraph.Walk.cons (e_v01 true false) SimpleGraph.Walk.nil)
        exact ⟨⟨p0, by dsimp; simp [p0, hc₀]; omega⟩, ⟨p1, by dsimp; simp [p1, p0, hc₀]; omega⟩⟩
    refine ⟨fun ⟨a, b, u⟩ => ?_, fun ⟨a₁, b₁, u₁⟩ ⟨a₂, b₂, u₂⟩ => ?_⟩
    · rcases to10 (a, b, u) with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
      cases a <;> cases b <;> refine ⟨⟨p0, ?_⟩, ⟨p1, ?_⟩⟩ <;>
        (simp only [] at hp0 hp1; first | exact le_max_of_le_left (by omega) |
          exact le_max_of_le_right (by omega))
    · rcases to10 (a₁, b₁, u₁) with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
      rcases to10 (a₂, b₂, u₂) with ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
      -- Also direct `01 ↔ 00` walk of length `≤ e₀ + e₀ + 1`!
      rcases he₀ u₁ with ⟨w10, hw10⟩; rcases he₀ u₂ with ⟨w20, hw20⟩
      rcases hcopy_walk a₁ b₁ w10 with ⟨c10, hc10⟩
      rcases hcopy_walk a₂ b₂ w20 with ⟨c20, hc20⟩
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
      · exact ⟨c10.append c20.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc10, hc20]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨c10.append (SimpleGraph.Walk.cons e_01_00.symm c20.reverse),
          by
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
            SimpleGraph.Walk.length_cons, hc10, hc20]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c10.append (SimpleGraph.Walk.cons e_01_00 c20.reverse),
          by
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
            SimpleGraph.Walk.length_cons, hc10, hc20]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨c10.append c20.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc10, hc20]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c10.append c20.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc10, hc20]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c10.append c20.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc10, hc20]
          exact le_max_of_le_left (by omega)⟩
  have hecc_mode1 : mode = true →
      (∀ p : Bool × Bool × (Fin (2 * m - 1) → Bool),
        (∃ w : Tm.Walk p (false, true, v₀), w.length ≤ max (e₀ + 1) (e₁ + 3)) ∧
        (∃ w : Tm.Walk p (false, true, v₁), w.length ≤ max (e₀ + 2) (e₁ + 4))) ∧
      HasDiameterAtMost Tm (max (2 * e₁ + 5) (max (e₀ + e₁ + 3) (2 * e₀ + 1))) := by
    intro hm1
    have e_10_00 : Tm.Adj (true, false, v₁) (false, false, v₁) :=
      Or.inr (Or.inr ⟨by simp, rfl, rfl, rfl, by simp [hm1]⟩)
    have e_00_01 : Tm.Adj (false, false, v₀) (false, true, v₀) :=
      Or.inr (Or.inl ⟨rfl, by simp, rfl, rfl, Or.inr rfl⟩)
    have e_11_01 : Tm.Adj (true, true, v₁) (false, true, v₁) :=
      Or.inr (Or.inr ⟨by simp, rfl, rfl, rfl, by simp [hm1]⟩)
    have e_v01 : ∀ a b, Tm.Adj (a, b, v₀) (a, b, v₁) :=
      fun a b => Or.inl ⟨rfl, rfl, hadj₀₁⟩
    have to01 : ∀ p : Bool × Bool × (Fin (2 * m - 1) → Bool),
        (∃ w : Tm.Walk p (false, true, v₀),
          w.length ≤ match p.1, p.2.1 with
            | false, true => e₀ | true, true => e₁ + 2
            | false, false => e₀ + 1 | true, false => e₁ + 3) ∧
        (∃ w : Tm.Walk p (false, true, v₁),
          w.length ≤ match p.1, p.2.1 with
            | false, true => e₁ | true, true => e₁ + 1
            | false, false => e₀ + 2 | true, false => e₁ + 4) := by
      rintro ⟨a, b, u⟩
      rcases he₀ u with ⟨w₀, hw₀⟩; rcases he₁ u with ⟨w₁, hw₁⟩
      rcases hcopy_walk a b w₀ with ⟨c₀, hc₀⟩
      rcases hcopy_walk a b w₁ with ⟨c₁, hc₁⟩
      cases a <;> cases b
      · let p0 : Tm.Walk (false, false, u) (false, true, v₀) :=
          c₀.append (SimpleGraph.Walk.cons e_00_01 SimpleGraph.Walk.nil)
        let p1 := p0.append (SimpleGraph.Walk.cons (e_v01 false true) SimpleGraph.Walk.nil)
        exact ⟨⟨p0, by dsimp; simp [p0, hc₀]; omega⟩, ⟨p1, by dsimp; simp [p1, p0, hc₀]; omega⟩⟩
      · exact ⟨⟨c₀, by dsimp; omega⟩, ⟨c₁, by dsimp; omega⟩⟩
      · let p0 : Tm.Walk (true, false, u) (false, true, v₀) :=
          c₁.append (SimpleGraph.Walk.cons e_10_00
            (SimpleGraph.Walk.cons (e_v01 false false).symm
              (SimpleGraph.Walk.cons e_00_01 SimpleGraph.Walk.nil)))
        let p1 := p0.append (SimpleGraph.Walk.cons (e_v01 false true) SimpleGraph.Walk.nil)
        exact ⟨⟨p0, by simp [p0, hc₁]; omega⟩, ⟨p1, by dsimp; simp [p1, p0, hc₁]; omega⟩⟩
      · let p1 : Tm.Walk (true, true, u) (false, true, v₁) :=
          c₁.append (SimpleGraph.Walk.cons e_11_01 SimpleGraph.Walk.nil)
        let p0 := p1.append (SimpleGraph.Walk.cons (e_v01 false true).symm SimpleGraph.Walk.nil)
        exact ⟨⟨p0, by dsimp; simp [p0, p1, hc₁]; omega⟩, ⟨p1, by dsimp; simp [p1, hc₁]; omega⟩⟩
    refine ⟨fun ⟨a, b, u⟩ => ?_, fun ⟨a₁, b₁, u₁⟩ ⟨a₂, b₂, u₂⟩ => ?_⟩
    · rcases to01 (a, b, u) with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
      cases a <;> cases b <;> refine ⟨⟨p0, ?_⟩, ⟨p1, ?_⟩⟩ <;>
        (simp only [] at hp0 hp1; first | exact le_max_of_le_left (by omega) |
          exact le_max_of_le_right (by omega))
    · rcases to01 (a₁, b₁, u₁) with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
      rcases to01 (a₂, b₂, u₂) with ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
      rcases he₁ u₁ with ⟨w11, hw11⟩; rcases he₁ u₂ with ⟨w21, hw21⟩
      rcases hcopy_walk a₁ b₁ w11 with ⟨c11, hc11⟩
      rcases hcopy_walk a₂ b₂ w21 with ⟨c21, hc21⟩
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
      · exact ⟨c11.append c21.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc11, hc21]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c11.append (SimpleGraph.Walk.cons e_10_00.symm c21.reverse),
          by
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
            SimpleGraph.Walk.length_cons, hc11, hc21]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c11.append c21.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc11, hc21]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c11.append (SimpleGraph.Walk.cons e_10_00 c21.reverse),
          by
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
            SimpleGraph.Walk.length_cons, hc11, hc21]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p0.append q0.reverse, by
          simp only [] at hp0 hq0
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c11.append c21.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc11, hc21]
          exact le_max_of_le_left (by omega)⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨p1.append q1.reverse, by
          simp only [] at hp1 hq1
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega⟩
      · exact ⟨c11.append c21.reverse, by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hc11, hc21]
          exact le_max_of_le_left (by omega)⟩
  have hTm_conn : Tm.Connected :=
    { preconnected := fun p q => by
        cases hmd : mode
        · exact let ⟨w, _⟩ := (hecc_mode0 hmd).2 p q; ⟨w⟩
        · exact let ⟨w, _⟩ := (hecc_mode1 hmd).2 p q; ⟨w⟩
      nonempty := ⟨(false, false, v₀)⟩ }
  -- Acyclicity of `Tm`: quotient path `P_4` on `Bool × Bool` has strict rank `0, 1, 2, 3`
  -- `0, 1, 2, 3` with a unique cross-edge between consecutive ranks!
  have hTm_acyc : Tm.IsAcyclic := by
    let Q : SimpleGraph (Bool × Bool) :=
      { Adj := fun x y =>
          (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (mode = false ∨ x.1 = false)) ∨
          (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ (if mode = false then x.2 = false else True))
        symm := ⟨fun x y h =>
          h.imp (fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.imp_right fun hx => h1 ▸ hx⟩)
            (fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, by rwa [← h2]⟩)⟩
        loopless := ⟨fun _ h => h.elim (fun ⟨_, h2, _⟩ => h2 rfl) (fun ⟨h1, _, _⟩ => h1 rfl)⟩ }
    have hQ_acyc : Q.IsAcyclic := by
      let rk : Bool × Bool → ℕ := fun ab =>
        if mode = false then
          match ab with | (false, true) => 0 | (false, false) => 1
                        | (true, false) => 2 | (true, true) => 3
        else
          match ab with | (true, false) => 0 | (false, false) => 1
                        | (false, true) => 2 | (true, true) => 3
      have hrk_adj : ∀ {x y : Bool × Bool}, Q.Adj x y → rk x + 1 = rk y ∨ rk y + 1 = rk x := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · dsimp at h1 h2 h3; subst h1
          cases mode <;> cases a₁ <;> cases b₁ <;> cases b₂ <;>
            first | exact (h2 rfl).elim | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; simp at h3)
        · dsimp at h1 h2 h3; subst h2
          cases mode <;> cases a₁ <;> cases a₂ <;> cases b₁ <;>
            first | exact (h1 rfl).elim | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; simp at h3)
      have hrk_inj : Function.Injective rk := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        cases mode <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
          first | rfl | cases h
      intro v p hcyc
      rcases Finset.exists_max_image p.support.toFinset rk
        ⟨v, List.mem_toFinset.2 p.start_mem_support⟩ with ⟨w, hwF, hmax⟩
      have hw : w ∈ p.support := List.mem_toFinset.1 hwF
      have hrot := hcyc.rotate hw
      have hle_all : ∀ z ∈ (p.rotate w hw).support, rk z ≤ rk w := fun z hz =>
        hmax z (List.mem_toFinset.2 (mem_support_of_mem_rotate p hw hz))
      have hl3 := hrot.three_le_length
      cases hq : p.rotate w hw with
      | nil => simp [hq] at hl3
      | @cons w a _ hwa rest =>
        cases hr : rest.reverse with
        | nil =>
          have : rest.length = 0 := by simpa using congrArg SimpleGraph.Walk.length hr
          simp [hq, this] at hl3
        | @cons w b a hwb rtail =>
          have ha_le : rk a ≤ rk w := hle_all a (by simp [hq, SimpleGraph.Walk.support_cons])
          have hb_le : rk b ≤ rk w := hle_all b (by
            have : b ∈ rest.support := by
              rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hr]
              simp [SimpleGraph.Walk.support_cons]
            simp [hq, SimpleGraph.Walk.support_cons, this])
          have h1 := hrk_adj hwa; have h2 := hrk_adj hwb
          have hab : a = b := hrk_inj (by omega)
          subst hab
          have hnd : rest.support.Nodup := by
            simpa [hq, SimpleGraph.Walk.support_cons] using hrot.support_nodup
          have hrev : (SimpleGraph.Walk.cons hwb rtail).support.Nodup := by
            have he1 : rest.support.reverse = (SimpleGraph.Walk.cons hwb rtail).support := by
              rw [← hr, SimpleGraph.Walk.support_reverse]
            exact he1 ▸ List.nodup_reverse.2 hnd
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hrev
          cases rtail with
          | nil =>
            have : rest.length = 1 := by simpa using congrArg SimpleGraph.Walk.length hr
            simp [hq, this] at hl3
          | @cons a _ a _ r2 => exact (List.nodup_cons.1 hrev.2).1 r2.end_mem_support
    let pr : Bool × Bool × (Fin (2 * m - 1) → Bool) → Bool × Bool := fun p => (p.1, p.2.1)
    have hcross_inj : ∀ {p₁ q₁ p₂ q₂},
        Tm.Adj p₁ q₁ → pr p₁ ≠ pr q₁ → Tm.Adj p₂ q₂ → pr p₂ ≠ pr q₂ →
        s(pr p₁, pr q₁) = s(pr p₂, pr q₂) → s(p₁, q₁) = s(p₂, q₂) := by
      rintro ⟨a₁, b₁, u₁⟩ ⟨c₁, d₁, w₁⟩ ⟨a₂, b₂, u₂⟩ ⟨c₂, d₂, w₂⟩ h1 n1 h2 n2 hs
      have htype : ∀ {a b u c d w}, Tm.Adj (a, b, u) (c, d, w) → (a, b) ≠ (c, d) →
          (a = c ∧ u = v₀ ∧ w = v₀) ∨ (b = d ∧ u = v₁ ∧ w = v₁) := by
        intro a b u c d w h hn
        rcases h with ⟨g1, g2, _⟩ | ⟨g1, _, g3, g4, _⟩ | ⟨_, g2, g3, g4, _⟩
        · exact (hn (Prod.ext g1 g2)).elim
        · exact Or.inl ⟨g1, g3, g4⟩
        · exact Or.inr ⟨g2, g3, g4⟩
      rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rcases Prod.mk.inj e1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
        rcases htype h1 n1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases htype h2 n2 with ⟨h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩ <;>
          first | rfl | exact (n1 (Prod.ext rfl h')).elim | exact (n1 (Prod.ext h' rfl)).elim
      · rcases Prod.mk.inj e1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
        rcases htype h1 n1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases htype h2 n2 with ⟨h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩ <;>
          first | exact Sym2.eq_swap | exact (n1 (Prod.ext rfl h'.symm)).elim |
            exact (n1 (Prod.ext h'.symm rfl)).elim
    intro v p hcyc
    have projQ : ∀ {x y} (w : Tm.Walk x y), w.edges.Nodup →
        ∃ wQ : Q.Walk (pr x) (pr y), wQ.edges.Nodup ∧
          (∀ eg ∈ wQ.edges, ∃ p₁ q₁, s(p₁, q₁) ∈ w.edges ∧ Tm.Adj p₁ q₁ ∧
            pr p₁ ≠ pr q₁ ∧ eg = s(pr p₁, pr q₁)) ∧
          (wQ.length = 0 → ∀ z ∈ w.support, pr z = pr x) := by
      intro x y w hnd; induction w with
      | nil =>
        exact ⟨SimpleGraph.Walk.nil, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
          fun _ z hz => by rw [List.mem_singleton.1 hz]⟩
      | @cons x z y hxz rest ih =>
        rcases List.nodup_cons.1 hnd with ⟨hnot, hndr⟩
        rcases ih hndr with ⟨wQ, hQnd, hpre, hz0⟩
        by_cases hpr : pr x = pr z
        · refine ⟨wQ.copy hpr.symm rfl, by simpa using hQnd, fun eg heg => ?_, fun h0 t ht => ?_⟩
          · rcases hpre eg (by simpa using heg) with ⟨p₁, q₁, hm, ha, hn, hee⟩
            exact ⟨p₁, q₁, List.mem_cons_of_mem _ hm, ha, hn, hee⟩
          · rcases List.mem_cons.1 (by simpa [SimpleGraph.Walk.support_cons] using ht) with rfl | h
            · rfl
            · exact (hz0 (by simpa using h0) t h).trans hpr.symm
        · have hQxz : Q.Adj (pr x) (pr z) := by
            rcases hxz with ⟨g1, g2, _⟩ | ⟨g1, g2, _, _, g5⟩ | ⟨g1, g2, _, _, g5⟩
            · exact (hpr (Prod.ext g1 g2)).elim
            · exact Or.inl ⟨g1, g2, g5⟩
            · exact Or.inr ⟨g1, g2, g5⟩
          refine ⟨SimpleGraph.Walk.cons hQxz wQ, List.nodup_cons.2 ⟨fun hm => ?_, hQnd⟩,
            fun eg heg => ?_, fun h0 => by simp at h0⟩
          · rcases hpre _ hm with ⟨p₁, q₁, hmr, ha, hn, hee⟩
            change s(x, z) ∉ rest.edges at hnot
            rw [hcross_inj hxz hpr ha hn hee] at hnot; exact hnot hmr
          · rcases List.mem_cons.1 heg with rfl | htl
            · exact ⟨x, z, List.mem_cons_self, hxz, hpr, rfl⟩
            · rcases hpre eg htl with ⟨p₁, q₁, hmr, ha, hn, hee⟩
              exact ⟨p₁, q₁, List.mem_cons_of_mem _ hmr, ha, hn, hee⟩
    rcases projQ p hcyc.edges_nodup with ⟨wQ, hQnd, _, hz0⟩
    by_cases hl0 : wQ.length = 0
    · have hall := hz0 hl0
      have fw : ∀ {x y} (w : Tm.Walk x y), (∀ z ∈ w.support, pr z = pr v) →
          ∃ wT : T.Walk x.2.2 y.2.2, wT.length = w.length ∧
            wT.support = w.support.map (fun z => z.2.2) := by
        intro x y w hw; induction w with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl, by simp⟩
        | @cons x z y hxz rest ih =>
          have hx := hw x (by simp [SimpleGraph.Walk.support_cons])
          have hz := hw z (by simp [SimpleGraph.Walk.support_cons])
          have hxy : pr x = pr z := hx.trans hz.symm
          have ht : T.Adj x.2.2 z.2.2 := by
            rcases hxz with ⟨_, _, g⟩ | ⟨_, g2, _, _, _⟩ | ⟨g1, _, _, _, _⟩
            · exact g
            · exact (g2 (Prod.mk.inj hxy).2).elim
            · exact (g1 (Prod.mk.inj hxy).1).elim
          rcases ih (fun t ht' => hw t (by simp [SimpleGraph.Walk.support_cons, ht']))
            with ⟨wT, wl, ws⟩
          exact ⟨SimpleGraph.Walk.cons ht wT, by simp [wl],
            by simp [SimpleGraph.Walk.support_cons, ws]⟩
      rcases fw p hall with ⟨wT, wl, ws⟩
      have hndT : wT.support.tail.Nodup := by
        rw [ws, ← List.map_tail]
        have aux : ∀ l : List (Bool × Bool × (Fin (2 * m - 1) → Bool)), l.Nodup →
            (∀ z ∈ l, pr z = pr v) → (l.map fun z => z.2.2).Nodup := by
          intro l hl hcl; induction l with
          | nil => exact List.nodup_nil
          | cons a tl ihl =>
            rcases List.nodup_cons.1 hl with ⟨ha, htl⟩
            refine List.nodup_cons.2 ⟨fun hm => ?_,
              ihl htl fun z hz => hcl z (List.mem_cons_of_mem a hz)⟩
            rcases List.mem_map.1 hm with ⟨b, hb, hbf⟩
            have hab : a = b := by
              have hpab := (hcl a List.mem_cons_self).trans
                (hcl b (List.mem_cons_of_mem a hb)).symm
              rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
              rcases Prod.mk.inj hpab with ⟨rfl, rfl⟩
              exact Prod.ext rfl (Prod.ext rfl hbf.symm)
            exact ha (hab ▸ hb)
        exact aux p.support.tail hcyc.support_nodup fun z hz => hall z (List.mem_of_mem_tail hz)
      have hl3 : 3 ≤ wT.length := by rw [wl]; exact hcyc.three_le_length
      exact hT.2.isAcyclic wT (isCycle_of_support_nodup hl3 hndT)
    · exact not_closed_trail_of_isAcyclic hQ_acyc wQ hQnd
        (fun hn => hl0 (SimpleGraph.Walk.length_eq_zero_iff.2 hn))
  let φ : Tm ≃g T' := { toEquiv := e, map_rel_iff' := by intro x y; simp [T'] }
  have hint_Tm : ∀ p, IsInternalVertex Tm p ↔ IsInternalVertex T p.2.2 := by
    rintro ⟨a, b, u⟩
    refine ⟨?_, fun ⟨x₁, x₂, hx, t1, t2⟩ =>
      ⟨(a, b, x₁), (a, b, x₂), fun h => hx (Prod.mk.inj (Prod.mk.inj h).2).2,
        Or.inl ⟨rfl, rfl, t1⟩, Or.inl ⟨rfl, rfl, t2⟩⟩⟩
    rintro ⟨q₁, q₂, hq, h1, h2⟩
    have hc : ∀ {q}, Tm.Adj (a, b, u) q →
        (q.1 = a ∧ q.2.1 = b ∧ T.Adj u q.2.2) ∨ IsInternalVertex T u := by
      intro q h
      rcases h with ⟨g1, g2, g3⟩ | ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩
      · exact Or.inl ⟨g1.symm, g2.symm, g3⟩
      · exact Or.inr hi₀
      · exact Or.inr hi₁
    rcases hc h1 with ⟨c1, b1, t1⟩ | hi
    · rcases hc h2 with ⟨c2, b2, t2⟩ | hi
      · refine ⟨q₁.2.2, q₂.2.2, fun he => hq ?_, t1, t2⟩
        rcases q₁ with ⟨_, _, _⟩; rcases q₂ with ⟨_, _, _⟩
        dsimp at c1 b1 c2 b2 he; subst c1 b1 c2 b2 he; rfl
      · exact hi
    · exact hi
  have hint_T' : ∀ w, IsInternalVertex T' w ↔ IsInternalVertex T (e.symm w).2.2 := by
    intro w; rw [← hint_Tm (e.symm w)]
    exact ⟨fun ⟨x, y, hxy, h1, h2⟩ => ⟨e.symm x, e.symm y, fun h => hxy (e.symm.injective h),
      h1, h2⟩,
      fun ⟨x, y, hxy, h1, h2⟩ => ⟨e x, e y, fun h => hxy (e.injective h),
        by simpa [T'] using h1, by simpa [T'] using h2⟩⟩
  let a₀ : Bool := if mode = false then true else false
  let b₀ : Bool := if mode = false then false else true
  let v₀' := e (a₀, b₀, v₀)
  let v₁' := e (a₀, b₀, v₁)
  have hcls' : ∀ (a b : Bool) (u : Fin (2 * m - 1) → Bool),
      isClassBit (m + 1) (fourCopyEmbed m a b u) = isClassBit m u := by
    intro a b u; dsimp [isClassBit, fourCopyEmbed]
    rw [dif_pos (by omega), dif_neg (by omega), if_neg (by omega),
      dif_neg (by omega), if_neg (by omega)]
  have liftW : ∀ {p q} (w : Tm.Walk p q), ∃ w' : T'.Walk (e p) (e q), w'.length = w.length :=
    fun w => ⟨w.map φ.toHom, SimpleGraph.Walk.length_map _ _⟩
  refine ⟨⟨hle, φ.isTree_iff.1 ⟨hTm_conn, hTm_acyc⟩⟩, hint_T',
    (hcls' a₀ b₀ v₀).trans hc₀, (hcls' a₀ b₀ v₁).trans hc₁,
    (hint_T' v₀').2 (by simpa [v₀'] using hi₀),
    (hint_T' v₁').2 (by simpa [v₁'] using hi₁),
    by change Tm.Adj (e.symm v₀') (e.symm v₁'); simp only [v₀', v₁', Equiv.symm_apply_apply]
       exact Or.inl ⟨rfl, rfl, hadj₀₁⟩, ?_⟩
  by_cases hmd0 : mode = false
  · rw [if_pos hmd0]
    have hmd := hmd0
    rcases hecc_mode0 hmd with ⟨hecc, hdm⟩
    refine ⟨fun w => ?_, fun w => ?_, fun x y => ?_⟩
    · rcases (hecc (e.symm w)).1 with ⟨pw, hpw⟩
      rcases liftW pw with ⟨pw', hpw'⟩
      have hw : e (e.symm w) = w := e.apply_symm_apply w
      have hv : e (true, false, v₀) = v₀' := by simp [v₀', a₀, b₀, hmd]
      exact ⟨pw'.copy hw hv, ((pw'.length_copy hw hv).trans hpw').symm ▸ hpw⟩
    · rcases (hecc (e.symm w)).2 with ⟨pw, hpw⟩
      rcases liftW pw with ⟨pw', hpw'⟩
      have hw : e (e.symm w) = w := e.apply_symm_apply w
      have hv : e (true, false, v₁) = v₁' := by simp [v₁', a₀, b₀, hmd]
      exact ⟨pw'.copy hw hv, ((pw'.length_copy hw hv).trans hpw').symm ▸ hpw⟩
    · rcases hdm (e.symm x) (e.symm y) with ⟨pw, hpw⟩
      rcases liftW pw with ⟨pw', hpw'⟩
      exact ⟨pw'.copy (e.apply_symm_apply x) (e.apply_symm_apply y),
        by rw [SimpleGraph.Walk.length_copy, hpw']; exact hpw⟩
  · rw [if_neg hmd0]
    have hmd : mode = true := by cases mode <;> simp_all
    rcases hecc_mode1 hmd with ⟨hecc, hdm⟩
    refine ⟨fun w => ?_, fun w => ?_, fun x y => ?_⟩
    · rcases (hecc (e.symm w)).1 with ⟨pw, hpw⟩
      rcases liftW pw with ⟨pw', hpw'⟩
      have hw : e (e.symm w) = w := e.apply_symm_apply w
      have hv : e (false, true, v₀) = v₀' := by simp [v₀', a₀, b₀, hmd]
      exact ⟨pw'.copy hw hv, ((pw'.length_copy hw hv).trans hpw').symm ▸ hpw⟩
    · rcases (hecc (e.symm w)).2 with ⟨pw, hpw⟩
      rcases liftW pw with ⟨pw', hpw'⟩
      have hw : e (e.symm w) = w := e.apply_symm_apply w
      have hv : e (false, true, v₁) = v₁' := by simp [v₁', a₀, b₀, hmd]
      exact ⟨pw'.copy hw hv, ((pw'.length_copy hw hv).trans hpw').symm ▸ hpw⟩
    · rcases hdm (e.symm x) (e.symm y) with ⟨pw, hpw⟩
      rcases liftW pw with ⟨pw', hpw'⟩
      exact ⟨pw'.copy (e.apply_symm_apply x) (e.apply_symm_apply y),
        by rw [SimpleGraph.Walk.length_copy, hpw']; exact hpw⟩

/-- **All-`k` alternating four-copy recursive dual-cube lift (`+6` asymptotic diameter step)**: for
every `m ≥ 2` and `k ≥ 2`, if `F_m` admits a `k`-CIST family `T` of diameter at most `D`, then for
every `t ≥ 1`, `F_{m + t}` admits a `k`-CIST family `T'` with `HasDiameterAtMost (T' i)
(2 * D + 6 * t - 1)` for all `i : Fin k` (in particular `HasCISTs (dualCube m) k →
HasCISTs (dualCube (m + 1)) k`). -/
theorem dualCube_recursive_four_copy_lift {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (D : ℕ)
    {T : Fin k → SimpleGraph (Fin (2 * m - 1) → Bool)} (hT : IsCISTFamily (dualCube m) T)
    (hD : ∀ i : Fin k, HasDiameterAtMost (T i) D) (t : ℕ) (ht : 1 ≤ t) :
    ∃ T' : Fin k → SimpleGraph (Fin (2 * (m + t) - 1) → Bool),
      IsCISTFamily (dualCube (m + t)) T' ∧
      ∀ i : Fin k, HasDiameterAtMost (T' i) (2 * D + 6 * t - 1) := by
  have hind : ∀ s : ℕ,
      ∃ (Ts : Fin k → SimpleGraph (Fin (2 * (m + s) - 1) → Bool))
        (v₀ v₁ : Fin k → Fin (2 * (m + s) - 1) → Bool)
        (e₀ e₁ : Fin k → ℕ),
        IsCISTFamily (dualCube (m + s)) Ts ∧
        (∀ i : Fin k, isClassBit (m + s) (v₀ i) = false ∧ isClassBit (m + s) (v₁ i) = true ∧
          IsInternalVertex (Ts i) (v₀ i) ∧ IsInternalVertex (Ts i) (v₁ i) ∧
          (Ts i).Adj (v₀ i) (v₁ i) ∧
          (∀ w, ∃ p : (Ts i).Walk w (v₀ i), p.length ≤ e₀ i) ∧
          (∀ w, ∃ p : (Ts i).Walk w (v₁ i), p.length ≤ e₁ i) ∧
          min (e₀ i) (e₁ i) ≤ D + 3 * s ∧
          max (e₀ i) (e₁ i) ≤ D + 3 * s + (if s = 0 then 0 else 1) ∧
          (1 ≤ s → HasDiameterAtMost (Ts i) (2 * D + 6 * s - 1))) := by
    intro s; induction s with
    | zero =>
      have hv := fun i => dualCube_cist_internal_cross_edge hm hk hT i
      let v₀ : Fin k → Fin (2 * m - 1) → Bool := fun i => Classical.choose (hv i)
      let v₁ : Fin k → Fin (2 * m - 1) → Bool :=
        fun i => Classical.choose (Classical.choose_spec (hv i))
      have hvs := fun i => Classical.choose_spec (Classical.choose_spec (hv i))
      refine ⟨T, v₀, v₁, fun _ => D, fun _ => D, hT, fun i => ?_⟩
      rcases hvs i with ⟨c0, c1, i0, i1, ha⟩
      exact ⟨c0, c1, i0, i1, ha, fun w => hD i w (v₀ i), fun w => hD i w (v₁ i),
        by simp, by simp, fun h => by omega⟩
    | succ s ih =>
      rcases ih with ⟨Ts, v₀, v₁, e₀, e₁, hTs, hspec⟩
      rcases (hasunuma_cist_iff _ Ts).1 hTs with ⟨hsp, hedg, hint⟩
      let mode : Fin k → Bool := fun i => if e₀ i ≤ e₁ i then false else true
      let eqv := fourCopyEquiv (m := m + s) (by omega)
      let Tnext : Fin k → SimpleGraph (Fin (2 * (m + s + 1) - 1) → Bool) :=
        fun i => SimpleGraph.comap eqv.symm (fourCopyTreeStep (m + s) (Ts i) (v₀ i) (v₁ i) (mode i))
      let v₀' : Fin k → Fin (2 * (m + s + 1) - 1) → Bool := fun i =>
        fourCopyEmbed (m + s) (if mode i = false then true else false)
          (if mode i = false then false else true) (v₀ i)
      let v₁' : Fin k → Fin (2 * (m + s + 1) - 1) → Bool := fun i =>
        fourCopyEmbed (m + s) (if mode i = false then true else false)
          (if mode i = false then false else true) (v₁ i)
      let e₀' : Fin k → ℕ := fun i =>
        if mode i = false then max (e₀ i + 4) (e₁ i + 2) else max (e₀ i + 1) (e₁ i + 3)
      let e₁' : Fin k → ℕ := fun i =>
        if mode i = false then max (e₀ i + 3) (e₁ i + 1) else max (e₀ i + 2) (e₁ i + 4)
      have hst := fun i : Fin k =>
        fourCopyTreeStep_spec (m := m + s) (by omega) (hsp i) (hspec i).1 (hspec i).2.1
          (hspec i).2.2.1 (hspec i).2.2.2.1 (hspec i).2.2.2.2.1
          (hspec i).2.2.2.2.2.1 (hspec i).2.2.2.2.2.2.1 (mode i)
      have hCIST : IsCISTFamily (dualCube (m + s + 1)) Tnext := by
        refine (hasunuma_cist_iff _ Tnext).2 ⟨fun i => (hst i).1, ?_, ?_⟩
        · intro i j hij
          rw [SimpleGraph.disjoint_left]
          intro x y hi hj
          rcases hi with ⟨a1, b1, ti⟩ | ⟨_, nb1, r1, _, _⟩ | ⟨na1, _, r1, _, _⟩
          · rcases hj with ⟨_, _, tj⟩ | ⟨_, nb2, _, _, _⟩ | ⟨na2, _, _, _, _⟩
            · exact (hedg hij).le_bot ⟨ti, tj⟩
            · exact nb2 b1
            · exact na2 a1
          · rcases hj with ⟨_, b2, _⟩ | ⟨_, _, r2, _, _⟩ | ⟨_, b2, _, _, _⟩
            · exact nb1 b2
            · exact hint hij (eqv.symm x).2.2
                ⟨r1.symm ▸ (hspec i).2.2.1, r2.symm ▸ (hspec j).2.2.1⟩
            · exact nb1 b2
          · rcases hj with ⟨a2, _, _⟩ | ⟨a2, _, _, _, _⟩ | ⟨_, _, r2, _, _⟩
            · exact na1 a2
            · exact na1 a2
            · exact hint hij (eqv.symm x).2.2
                ⟨r1.symm ▸ (hspec i).2.2.2.1, r2.symm ▸ (hspec j).2.2.2.1⟩
        · intro i j hij w ⟨hi, hj⟩
          exact hint hij (eqv.symm w).2.2 ⟨((hst i).2.1 w).1 hi, ((hst j).2.1 w).1 hj⟩
      refine ⟨Tnext, v₀', v₁', e₀', e₁', hCIST, fun i => ?_⟩
      rcases hst i with ⟨_, _, c0', c1', i0', i1', ha', hrest⟩
      have hmin := (hspec i).2.2.2.2.2.2.2.1
      have hmax := (hspec i).2.2.2.2.2.2.2.2.1
      by_cases hle01 : e₀ i ≤ e₁ i
      · have hm0 : mode i = false := if_pos hle01
        rw [if_pos hm0] at hrest
        rcases hrest with ⟨g0, g1, gdiam⟩
        refine ⟨c0', c1', i0', i1', ha',
          fun w => by rcases g0 w with ⟨p, hp⟩; exact ⟨p, by dsimp [e₀']; rw [if_pos hm0]; omega⟩,
            fun w => by rcases g1 w with ⟨p, hp⟩; exact ⟨p, by dsimp [e₁']; rw [if_pos hm0]; omega⟩,
          by dsimp [e₀', e₁']; rw [if_pos hm0, if_pos hm0]; split_ifs at hmax <;> omega,
          by dsimp [e₀', e₁']; rw [if_pos hm0, if_pos hm0]; split_ifs at hmax ⊢ <;> omega,
          fun _ x y => ?_⟩
        rcases gdiam x y with ⟨pw, hpw⟩
        have he0 : e₀ i ≤ D + 3 * s := (min_eq_left hle01) ▸ hmin
        have he1 : e₁ i ≤ D + 3 * s + 1 := le_trans (le_max_right _ _) (le_trans hmax (by
          split_ifs <;> omega))
        have hlen : pw.length ≤ 2 * D + 6 * (s + 1) - 1 :=
          le_trans hpw (max_le (by omega) (max_le (by omega) (by omega)))
        exact ⟨by dsimp only [Tnext]; exact pw, hlen⟩
      · have hm1 : mode i = true := if_neg hle01
        rw [if_neg (by simp [hm1])] at hrest
        rcases hrest with ⟨g0, g1, gdiam⟩
        refine ⟨c0', c1', i0', i1', ha',
          fun w => by
            rcases g0 w with ⟨p, hp⟩
            refine ⟨p, by dsimp [e₀']; rw [if_neg (by simp [hm1])]; omega⟩,
          fun w => by
            rcases g1 w with ⟨p, hp⟩
            refine ⟨p, by dsimp [e₁']; rw [if_neg (by simp [hm1])]; omega⟩,
          by dsimp [e₀', e₁']; rw [if_neg (by simp [hm1]), if_neg (by simp [hm1])]
             split_ifs at hmax <;> omega,
          by dsimp [e₀', e₁']; rw [if_neg (by simp [hm1]), if_neg (by simp [hm1])]
             split_ifs at hmax ⊢ <;> omega,
          fun _ x y => ?_⟩
        rcases gdiam x y with ⟨pw, hpw⟩
        have he1 : e₁ i ≤ D + 3 * s := (min_eq_right (Nat.le_of_not_le hle01)) ▸ hmin
        have he0 : e₀ i ≤ D + 3 * s + 1 := le_trans (le_max_left _ _) (le_trans hmax (by
          split_ifs <;> omega))
        have hlen : pw.length ≤ 2 * D + 6 * (s + 1) - 1 :=
          le_trans hpw (max_le (by omega) (max_le (by omega) (by omega)))
        exact ⟨by dsimp only [Tnext]; exact pw, hlen⟩
  rcases hind t with ⟨T', _, _, _, _, hT', hspec⟩
  exact ⟨T', hT', fun i => (hspec i).2.2.2.2.2.2.2.2.2 ht⟩

/-! ## Section 7: Hypercube monotonicity and the Hamming-syndrome `2 ^ r`-CIST construction -/

/-- **Hypercube dimension monotonicity for CISTs**: if `Q_n` (`n ≥ 1`) has `k ≥ 1` CISTs, then
`Q_m` also has `k` CISTs for every `m ≥ n`. -/
theorem hypercube_cist_monotone {n m k : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hk : 1 ≤ k)
    (h : HasCISTs (hypercube n) k) : HasCISTs (hypercube m) k := by
  have hstep : ∀ d : ℕ, 1 ≤ d → HasCISTs (hypercube d) k → HasCISTs (hypercube (d + 1)) k := by
    intro d hd hdk
    by_cases hk1 : k = 1
    · subst hk1; exact hasCISTs_one_of_connected (hypercube_connected (d + 1))
    · have hk2 : 2 ≤ k := by omega
      by_cases hd1 : d = 1
      · subst hd1; exact (hypercube_one_not_two_cists hk2 hdk).elim
      · have hd2 : 2 ≤ d := by omega
        rcases hdk with ⟨T, hT⟩
        rcases (hasunuma_cist_iff _ T).1 hT with ⟨hsp, hedg, hint⟩
        have hne := fun i : Fin k => (hypercube_cist_cores_generate hd2 hk2 hT i).1
        let u₀ : Fin k → Fin d → Bool := fun i => Classical.choose (hne i)
        have hu₀ : ∀ i : Fin k, IsInternalVertex (T i) (u₀ i) :=
          fun i => Classical.choose_spec (hne i)
        let T' : Fin k → SimpleGraph (Fin (d + 1) → Bool) := fun i =>
          { Adj := fun x y =>
              (x 0 = y 0 ∧ (T i).Adj (Fin.tail x) (Fin.tail y)) ∨
              (x 0 ≠ y 0 ∧ Fin.tail x = u₀ i ∧ Fin.tail y = u₀ i)
            symm := ⟨fun _ _ h =>
              h.imp (fun ⟨g1, g2⟩ => ⟨g1.symm, g2.symm⟩)
                (fun ⟨g1, g2, g3⟩ => ⟨g1.symm, g3, g2⟩)⟩
            loopless := ⟨fun _ h =>
              h.elim (fun ⟨_, g2⟩ => (T i).ne_of_adj g2 rfl) (fun ⟨g1, _, _⟩ => g1 rfl)⟩ }
        refine ⟨T', (hasunuma_cist_iff _ T').2 ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
        · intro x y h
          rcases h with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
          · rcases (hsp i).1 g2 with ⟨p, hp, hq⟩
            refine ⟨p.succ, hp, fun j hj => ?_⟩
            cases j using Fin.cases with
          | zero => exact g1
          | succ r => exact hq r fun e => hj (congrArg Fin.succ e)
          · refine ⟨0, g1, fun j hj => ?_⟩
            cases j using Fin.cases with
            | zero => exact (hj rfl).elim
            | succ r => exact (congrFun g2 r).trans (congrFun g3 r).symm
        · have hfw : ∀ (b : Bool) {u v : Fin d → Bool}, (T i).Walk u v →
              (T' i).Reachable (Fin.cons b u) (Fin.cons b v) := by
            intro b u v w; induction w with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons u z v huz _ ih =>
              exact (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, huz⟩)).trans ih
          have hto : ∀ x : Fin (d + 1) → Bool, (T' i).Reachable x (Fin.cons false (u₀ i)) := by
            intro x
            have hx : Fin.cons (x 0) (Fin.tail x) = x := by
              funext j; refine Fin.cases rfl (fun _ => rfl) j
            rcases (hsp i).2.connected.preconnected (Fin.tail x) (u₀ i) with ⟨w⟩
            have h1 : (T' i).Reachable x (Fin.cons (x 0) (u₀ i)) := hx ▸ hfw (x 0) w
            cases hx0 : x 0
            · exact hx0 ▸ h1
            · exact h1.trans (SimpleGraph.Adj.reachable
                (Or.inr ⟨by simp [hx0], rfl, rfl⟩))
          exact { preconnected := fun x y => (hto x).trans (hto y).symm
                  nonempty := ⟨Fin.cons false (u₀ i)⟩ }
        · intro v p hcyc
          have hno_cross : ∀ {x y : Fin (d + 1) → Bool} (w : (T' i).Walk x y),
              w.edges.Nodup → x 0 = y 0 → ∀ z ∈ w.support, z 0 = x 0 := by
            have hcross_eq : ∀ {a b : Fin (d + 1) → Bool}, (T' i).Adj a b → a 0 ≠ b 0 →
                s(a, b) = s(Fin.cons false (u₀ i), Fin.cons true (u₀ i)) := by
              intro a b hab hne
              rcases hab with ⟨g1, _⟩ | ⟨_, g2, g3⟩
              · exact (hne g1).elim
              · have ha : a = Fin.cons (a 0) (u₀ i) := funext fun j =>
                  Fin.cases rfl (fun r => congrFun g2 r) j
                have hb : b = Fin.cons (b 0) (u₀ i) := funext fun j =>
                  Fin.cases rfl (fun r => congrFun g3 r) j
                rw [ha, hb]
                cases ha0 : a 0 <;> cases hb0 : b 0
                · exact (hne (ha0.trans hb0.symm)).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne (ha0.trans hb0.symm)).elim
            have hmem_cross : ∀ {a b : Fin (d + 1) → Bool} (r : (T' i).Walk a b),
                a 0 ≠ b 0 → s(Fin.cons false (u₀ i), Fin.cons true (u₀ i)) ∈ r.edges := by
              intro a b r; induction r with
              | nil => intro h; exact (h rfl).elim
              | @cons a z b haz tl iht =>
                intro hne
                by_cases h1 : a 0 = z 0
                · exact List.mem_cons_of_mem _ (iht (h1 ▸ hne))
                · exact (hcross_eq haz h1) ▸ List.mem_cons_self
            intro x y w hnd hxy; induction w with
            | nil => intro z hz; cases List.mem_singleton.1 hz; rfl
            | @cons x z y hxz rest ihr =>
              rcases List.nodup_cons.1 hnd with ⟨hnot, hndr⟩
              have hxz0 : x 0 = z 0 := Classical.byContradiction fun hne =>
                hnot (by
                  change s(x, z) ∈ rest.edges
                  rw [hcross_eq hxz hne]
                  exact hmem_cross rest (fun hzy => hne (hxy.trans hzy.symm)))
              intro t ht
              rcases List.mem_cons.1 (by simpa [SimpleGraph.Walk.support_cons] using ht)
                with rfl | h
              · rfl
              · exact (ihr hndr (hxz0.symm.trans hxy) t h).trans hxz0.symm
          have hall0 := hno_cross p hcyc.edges_nodup rfl
          have fw : ∀ {x y : Fin (d + 1) → Bool} (w : (T' i).Walk x y),
              (∀ z ∈ w.support, z 0 = v 0) →
              ∃ wT : (T i).Walk (Fin.tail x) (Fin.tail y),
                wT.length = w.length ∧ wT.support = w.support.map Fin.tail := by
            intro x y w hw; induction w with
            | nil => exact ⟨SimpleGraph.Walk.nil, rfl, by simp⟩
            | @cons x z y hxz rest ihw =>
              have h1 := hw x (by simp [SimpleGraph.Walk.support_cons])
              have h2 := hw z (by simp [SimpleGraph.Walk.support_cons])
              have ht : (T i).Adj (Fin.tail x) (Fin.tail z) := by
                rcases hxz with ⟨_, g⟩ | ⟨g, _, _⟩
                · exact g
                · exact (g (h1.trans h2.symm)).elim
              rcases ihw (fun t ht' => hw t (by simp [SimpleGraph.Walk.support_cons, ht']))
                with ⟨wT, wl, ws⟩
              exact ⟨SimpleGraph.Walk.cons ht wT, by simp [wl],
                by simp [SimpleGraph.Walk.support_cons, ws]⟩
          rcases fw p hall0 with ⟨wT, wl, ws⟩
          have hndT : wT.support.tail.Nodup := by
            rw [ws, ← List.map_tail]
            have aux : ∀ l : List (Fin (d + 1) → Bool), l.Nodup →
                (∀ z ∈ l, z 0 = v 0) → (l.map Fin.tail).Nodup := by
              intro l hl hcl; induction l with
              | nil => exact List.nodup_nil
              | cons a tl ihl =>
                rcases List.nodup_cons.1 hl with ⟨ha, htl⟩
                refine List.nodup_cons.2 ⟨fun hm => ?_,
                  ihl htl fun z hz => hcl z (List.mem_cons_of_mem a hz)⟩
                rcases List.mem_map.1 hm with ⟨b, hb, hbf⟩
                have hab : a = b := funext fun j =>
                  Fin.cases ((hcl a List.mem_cons_self).trans
                    (hcl b (List.mem_cons_of_mem a hb)).symm)
                    (fun r => congrFun hbf.symm r) j
                exact ha (hab ▸ hb)
            exact aux p.support.tail hcyc.support_nodup fun z hz => hall0 z
              (List.mem_of_mem_tail hz)
          have hl3 : 3 ≤ wT.length := by rw [wl]; exact hcyc.three_le_length
          exact (hsp i).2.isAcyclic wT (isCycle_of_support_nodup hl3 hndT)
        · intro i j hij
          rw [SimpleGraph.disjoint_left]
          intro x y hi hj
          rcases hi with ⟨g1, ti⟩ | ⟨g1, g2, _⟩ <;> rcases hj with ⟨f1, tj⟩ | ⟨f1, f2, _⟩
          · exact (hedg hij).le_bot ⟨ti, tj⟩
          · exact f1 g1
          · exact g1 f1
          · exact hint hij (Fin.tail x) ⟨g2.symm ▸ hu₀ i, f2.symm ▸ hu₀ j⟩
        · intro i j hij v ⟨hi, hj⟩
          have hint_proj : ∀ idx : Fin k,
              IsInternalVertex (T' idx) v → IsInternalVertex (T idx) (Fin.tail v) := by
            intro idx ⟨a, b, hab, h1, h2⟩
            rcases h1 with ⟨c1, t1⟩ | ⟨_, r1, _⟩
            · rcases h2 with ⟨c2, t2⟩ | ⟨_, r2, _⟩
              · refine ⟨Fin.tail a, Fin.tail b, fun he => hab (funext fun r => ?_), t1, t2⟩
                exact Fin.cases (c1.symm.trans c2) (fun s => congrFun he s) r
              · exact r2.symm ▸ hu₀ idx
            · exact r1.symm ▸ hu₀ idx
          exact hint hij (Fin.tail v) ⟨hint_proj i hi, hint_proj j hj⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = n + t := ⟨m - n, by omega⟩
  induction t with
  | zero => exact h
  | succ t iht => exact hstep (n + t) (by omega) (iht (by omega))

private def bitVal : ∀ {r : ℕ}, (Fin r → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, s => (if s 0 = true then 1 else 0) + 2 * bitVal (Fin.tail s)

private lemma bitVal_lt : ∀ {r : ℕ} (s : Fin r → Bool), bitVal s < 2 ^ r
  | 0, _ => by simp [bitVal]
  | r + 1, s => by
    have ih := bitVal_lt (Fin.tail s)
    simp only [bitVal, Nat.pow_succ]
    split_ifs <;> omega

private lemma bitVal_zero : ∀ {r : ℕ}, bitVal (bitZero r) = 0
  | 0 => rfl
  | r + 1 => by
    change (if false = true then 1 else 0) + 2 * bitVal (bitZero r) = 0
    simp [bitVal_zero]

private lemma bitVal_inj : ∀ {r : ℕ} {s₁ s₂ : Fin r → Bool},
    bitVal s₁ = bitVal s₂ → s₁ = s₂
  | 0, s₁, s₂, _ => funext fun i => Fin.elim0 i
  | r + 1, s₁, s₂, h => by
    simp only [bitVal] at h
    have h0 : s₁ 0 = s₂ 0 := by
      cases h1 : s₁ 0 <;> cases h2 : s₂ 0 <;>
        simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h <;> first | rfl | omega
    have htl : Fin.tail s₁ = Fin.tail s₂ :=
      bitVal_inj (by rw [← h0] at h; cases h1 : s₁ 0 <;> simp only [h1, ↓reduceIte] at h <;> omega)
    funext i; exact Fin.cases h0 (fun j => congrFun htl j) i

private def bitOfNat : ∀ (r : ℕ), ℕ → (Fin r → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | r + 1, k => Fin.cons (if k % 2 = 1 then true else false) (bitOfNat r (k / 2))

private lemma bitVal_bitOfNat : ∀ (r k : ℕ), k < 2 ^ r → bitVal (bitOfNat r k) = k
  | 0, k, hk => by simp [bitVal]; omega
  | r + 1, k, hk => by
    have hk2 : k / 2 < 2 ^ r := by rw [Nat.pow_succ] at hk; omega
    dsimp only [bitOfNat, bitVal]
    rw [Fin.cons_zero, Fin.tail_cons, bitVal_bitOfNat r (k / 2) hk2]
    by_cases ho : k % 2 = 1
    · simp only [if_pos ho, ↓reduceIte]; omega
    · simp only [if_neg ho, Bool.false_eq_true, ↓reduceIte]; omega

private def hammingSyn (r : ℕ) (u : Fin (2 ^ r - 1) → Bool) : Fin r → Bool :=
  finsetBitXor ((Finset.univ.filter fun i : Fin (2 ^ r - 1) => u i = true).image
    fun i => bitOfNat r (i.1 + 1))

private lemma hammingSyn_zero (r : ℕ) : hammingSyn r (bitZero (2 ^ r - 1)) = bitZero r := by
  have hemp : (Finset.univ.filter fun i : Fin (2 ^ r - 1) => bitZero (2 ^ r - 1) i = true) = ∅ := by
    ext i; simp [bitZero]
  simp [hammingSyn, hemp, finsetBitXor_empty]

private lemma hammingSyn_bitFlip (r : ℕ) (u : Fin (2 ^ r - 1) → Bool) (i : Fin (2 ^ r - 1)) :
    hammingSyn r (bitFlip u i) = bitXor (hammingSyn r u) (bitOfNat r (i.1 + 1)) := by
  classical
  let f : Fin (2 ^ r - 1) → (Fin r → Bool) := fun j => bitOfNat r (j.1 + 1)
  have hfinj : Function.Injective f := by
    intro a b hab
    have ha : bitVal (f a) = a.1 + 1 := bitVal_bitOfNat r (a.1 + 1) (by have := a.2; omega)
    have hb : bitVal (f b) = b.1 + 1 := bitVal_bitOfNat r (b.1 + 1) (by have := b.2; omega)
    rw [hab] at ha; exact Fin.ext (by omega)
  let S := Finset.univ.filter fun j : Fin (2 ^ r - 1) => u j = true
  let S' := Finset.univ.filter fun j : Fin (2 ^ r - 1) => bitFlip u i j = true
  cases hui : u i
  · have hS' : S' = insert i S := by
      ext j; by_cases hj : j = i
      · subst hj; simp [S', S, bitFlip, hui]
      · simp [S', S, bitFlip, hj]
    have hnot : f i ∉ S.image f := fun hm => by
      rcases Finset.mem_image.1 hm with ⟨j, hj, hfj⟩
      have := hfinj hfj; subst this
      have := (Finset.mem_filter.1 hj).2; simp [hui] at this
    change finsetBitXor (S'.image f) = bitXor (finsetBitXor (S.image f)) (f i)
    rw [hS', Finset.image_insert, finsetBitXor_insert hnot, bitXor_comm]
  · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hui⟩
    have hS : S = insert i S' := by
      ext j; by_cases hj : j = i
      · subst hj; simp [S', S, bitFlip, hui]
      · simp [S', S, bitFlip, hj]
    have hnot : f i ∉ S'.image f := fun hm => by
      rcases Finset.mem_image.1 hm with ⟨j, hj, hfj⟩
      have := hfinj hfj; subst this
      have := (Finset.mem_filter.1 hj).2; simp [bitFlip, hui] at this
    have _ := hiS
    change finsetBitXor (S'.image f) = bitXor (finsetBitXor (S.image f)) (f i)
    rw [hS, Finset.image_insert, finsetBitXor_insert hnot, bitXor_comm (f i), bitXor_cancel_right]

/-- **Self-contained Hamming-syndrome construction of `2 ^ r` CISTs in hypercubes**: for every
`r ≥ 1` and every `n ≥ 4 * 2 ^ r - 3`, the `n`-dimensional hypercube `Q_n` admits `2 ^ r`
completely independent spanning trees. -/
theorem hypercube_syndrome_cists (r n : ℕ) (hr : 1 ≤ r) (hn : 4 * 2 ^ r - 3 ≤ n) :
    HasCISTs (hypercube n) (2 ^ r) := by
  let m : ℕ := 2 ^ r - 1
  have hm1 : 1 ≤ m := by
    have : 2 ≤ 2 ^ r := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hr)
    omega
  let n₀ : ℕ := 4 * 2 ^ r - 3
  have hn₀ : n₀ = 1 + 4 * m := by omega
  suffices hbase : HasCISTs (hypercube n₀) (2 ^ r) from
    hypercube_cist_monotone (by omega) hn (Nat.one_le_two_pow) hbase
  -- Work on the clean 5-tuple model `W = Bool × (Fin 4 → Fin m → Bool)` isomorphic to `Q_{n₀}`!
  let Blk := Fin m → Bool
  let W := Bool × (Fin 4 → Blk)
  let GW : SimpleGraph W :=
    { Adj := fun x y =>
        (x.1 ≠ y.1 ∧ x.2 = y.2) ∨
        (x.1 = y.1 ∧ ∃ b : Fin 4, (hypercube m).Adj (x.2 b) (y.2 b) ∧
          ∀ b' : Fin 4, b' ≠ b → x.2 b' = y.2 b')
      symm := ⟨fun _ _ h =>
        h.imp (fun ⟨g1, g2⟩ => ⟨g1.symm, g2.symm⟩)
          (fun ⟨g1, b, gb, go⟩ => ⟨g1.symm, b, gb.symm, fun b' hb' => (go b' hb').symm⟩)⟩
      loopless := ⟨fun _ h =>
        h.elim (fun ⟨g1, _⟩ => g1 rfl) (fun ⟨_, _, gb, _⟩ => (hypercube m).ne_of_adj gb rfl)⟩ }
  have hGW_iso : GW ≃g hypercube n₀ := by
    let toQ : W → (Fin n₀ → Bool) := fun ⟨t, f⟩ p =>
      if hp0 : p.1 = 0 then t
      else f ⟨(p.1 - 1) / m, by
          have hp2 := p.2; have : p.1 - 1 < 4 * m := by dsimp [n₀, m] at hp2 ⊢; omega
          exact Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(p.1 - 1) % m,
            Nat.mod_lt _ (by omega)⟩
    let ofQ : (Fin n₀ → Bool) → W := fun u =>
      (u ⟨0, by omega⟩, fun b i => u ⟨1 + b.1 * m + i.1, by
        have hbm := Nat.mul_le_mul_right m (show b.1 ≤ 3 by have := b.2; omega)
        have := i.2; omega⟩)
    have hdiv : ∀ (b : Fin 4) (i : Fin m), (b.1 * m + i.1) / m = b.1 := fun b i => by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]
    have hmod : ∀ (b : Fin 4) (i : Fin m), (b.1 * m + i.1) % m = i.1 := fun b i => by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    have hidx : ∀ (b : Fin 4) (i : Fin m), 1 + b.1 * m + i.1 < n₀ := fun b i => by
      have := Nat.mul_le_mul_right m (show b.1 ≤ 3 by have := b.2; omega)
      have := i.2; omega
    have hdiv4 : ∀ q : Fin n₀, (q.1 - 1) / m < 4 := fun q =>
      Nat.div_lt_of_lt_mul (by have := q.2; omega)
    refine
      { toFun := toQ
        invFun := ofQ
        left_inv := fun ⟨t, f⟩ => by
          refine Prod.ext (by simp [toQ, ofQ]) (funext fun b => funext fun i => ?_)
          dsimp [toQ, ofQ]; rw [if_neg (by omega)]
          have hs : 1 + b.1 * m + i.1 - 1 = b.1 * m + i.1 := by omega
          simp only [hs, hdiv b i, hmod b i]
        right_inv := fun u => by
          funext p; dsimp [toQ, ofQ]
          by_cases hp0 : p.1 = 0
          · rw [if_pos hp0]; congr 1; exact Fin.ext hp0.symm
          · rw [if_neg hp0]; congr 1; refine Fin.ext ?_
            have hdm := Nat.div_add_mod (p.1 - 1) m; rw [mul_comm] at hdm; dsimp; omega
        map_rel_iff' := by
          intro ⟨t₁, f₁⟩ ⟨t₂, f₂⟩
          constructor
          · rintro ⟨p, hp, hq⟩
            by_cases hp0 : p.1 = 0
            · left
              refine ⟨by simpa [toQ, hp0] using hp, funext fun b => funext fun i => ?_⟩
              have h := hq ⟨1 + b.1 * m + i.1, hidx b i⟩
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
              dsimp [toQ] at h; rw [if_neg (by omega), if_neg (by omega)] at h
              have hs : 1 + b.1 * m + i.1 - 1 = b.1 * m + i.1 := by omega
              simpa [hs, hdiv b i, hmod b i] using h
            · right
              let b : Fin 4 := ⟨(p.1 - 1) / m, hdiv4 p⟩
              let i : Fin m := ⟨(p.1 - 1) % m, Nat.mod_lt _ (by omega)⟩
              have ht : t₁ = t₂ := by
                simpa [toQ] using hq ⟨0, by omega⟩ (fun e => hp0 (congrArg Fin.val e).symm)
              have hpeq : ∀ (b' : Fin 4) (i' : Fin m),
                  1 + b'.1 * m + i'.1 = p.1 → b' = b ∧ i' = i := by
                intro b' i' he
                have hs : p.1 - 1 = b'.1 * m + i'.1 := by omega
                exact ⟨Fin.ext (by dsimp [b]; rw [hs, hdiv b' i']),
                       Fin.ext (by dsimp [i]; rw [hs, hmod b' i'])⟩
              refine ⟨ht, b, ⟨i, by simpa [toQ, hp0, b, i] using hp, fun j hj => ?_⟩,
                fun b' hb' => funext fun j => ?_⟩
              · have h := hq ⟨1 + b.1 * m + j.1, hidx b j⟩
                  (fun e => hj (hpeq b j (congrArg Fin.val e)).2)
                dsimp [toQ] at h; rw [if_neg (by omega), if_neg (by omega)] at h
                have hs : 1 + b.1 * m + j.1 - 1 = b.1 * m + j.1 := by omega
                simpa [hs, hdiv b j, hmod b j] using h
              · have h := hq ⟨1 + b'.1 * m + j.1, hidx b' j⟩
                  (fun e => hb' (hpeq b' j (congrArg Fin.val e)).1)
                dsimp [toQ] at h; rw [if_neg (by omega), if_neg (by omega)] at h
                have hs : 1 + b'.1 * m + j.1 - 1 = b'.1 * m + j.1 := by omega
                simpa [hs, hdiv b' j, hmod b' j] using h
          · rintro (⟨ht, rfl⟩ | ⟨rfl, b, ⟨i, hi, hj⟩, ho⟩)
            · refine ⟨⟨0, by omega⟩, by simpa [toQ] using ht, fun q hq => ?_⟩
              have hq0 : q.1 ≠ 0 := fun e => hq (Fin.ext e)
              simp [toQ, hq0]
            · refine ⟨⟨1 + b.1 * m + i.1, hidx b i⟩, ?_, fun q hq => ?_⟩
              · dsimp [toQ]; rw [if_neg (by omega), if_neg (by omega)]
                have hs : 1 + b.1 * m + i.1 - 1 = b.1 * m + i.1 := by omega
                simpa [hs, hdiv b i, hmod b i] using hi
              · dsimp [toQ]
                by_cases hq0 : q.1 = 0
                · simp [hq0]
                · rw [if_neg hq0, if_neg hq0]
                  let bq : Fin 4 := ⟨(q.1 - 1) / m, hdiv4 q⟩
                  let iq : Fin m := ⟨(q.1 - 1) % m, Nat.mod_lt _ (by omega)⟩
                  by_cases hbb : bq = b
                  · have hii : iq ≠ i := fun e => hq (Fin.ext (by
                      have h1 : bq.1 = b.1 := congrArg Fin.val hbb
                      have h2 : iq.1 = i.1 := congrArg Fin.val e
                      have h3 := Nat.div_add_mod (q.1 - 1) m
                      dsimp [bq, iq] at h1 h2; rw [h1, h2, mul_comm] at h3; dsimp; omega))
                    change f₁ bq iq = f₂ bq iq; rw [hbb]; exact hj iq hii
                  · exact congrFun (ho bq hbb) iq }
  -- Construct `2 ^ r` CISTs on `GW` indexed by `s : Fin r → Bool`!
  let actSyn : W → (Fin r → Bool) := fun x =>
    if x.1 = false then bitXor (hammingSyn r (x.2 0)) (hammingSyn r (x.2 1))
    else bitXor (hammingSyn r (x.2 2)) (hammingSyn r (x.2 3))
  let decIdx : ∀ (g : Fin r → Bool), g ≠ bitZero r → Fin m := fun g hg =>
    ⟨bitVal g - 1, by
      have hlt := bitVal_lt g
      have hpos : 0 < bitVal g := Nat.pos_of_ne_zero fun h0 =>
        hg (bitVal_inj (h0.trans bitVal_zero.symm))
      omega⟩
  have hdec_syn : ∀ (g : Fin r → Bool) (hg : g ≠ bitZero r) (u : Blk),
      hammingSyn r (bitFlip u (decIdx g hg)) = bitXor (hammingSyn r u) g := by
    intro g hg u
    rw [hammingSyn_bitFlip]
    have hpos : 0 < bitVal g := Nat.pos_of_ne_zero fun h0 =>
      hg (bitVal_inj (h0.trans bitVal_zero.symm))
    have hsub : (decIdx g hg).1 + 1 = bitVal g := by dsimp [decIdx]; omega
    have hcode : bitOfNat r ((decIdx g hg).1 + 1) = g := by
      apply bitVal_inj
      rw [hsub, bitVal_bitOfNat r (bitVal g) (bitVal_lt g)]
    rw [hcode]
  let rep : (Fin r → Bool) → Blk := fun s =>
    if hs : s = bitZero r then bitZero m else bitFlip (bitZero m) (decIdx s hs)
  have hrep_syn : ∀ s : Fin r → Bool, hammingSyn r (rep s) = s := by
    intro s; dsimp [rep]
    split_ifs with hs
    · subst hs; exact hammingSyn_zero r
    · rw [hdec_syn s hs, hammingSyn_zero r, zero_bitXor]
  let core : (Fin r → Bool) → Set W := fun s => {x | actSyn x = s}
  let updBlk : W → Fin 4 → Blk → W := fun x b u =>
    (x.1, fun b' => if b' = b then u else x.2 b')
  have hupd_adj : ∀ (x : W) (b : Fin 4) (i : Fin m),
      GW.Adj x (updBlk x b (bitFlip (x.2 b) i)) := fun x b i =>
    Or.inr ⟨rfl, b, by simpa [updBlk] using hypercube_adj_bitFlip (x.2 b) i,
      fun b' hb' => by simp [updBlk, hb']⟩
  have hwalk_blk : ∀ (s : Fin r → Bool) (x : W) (b : Fin 4) (target : Blk),
      (hxs : actSyn x = s) →
      (hinact : (x.1 = false ∧ (b = 2 ∨ b = 3)) ∨ (x.1 = true ∧ (b = 0 ∨ b = 1))) →
      (GW.induce (core s)).Reachable ⟨x, hxs⟩
        ⟨updBlk x b target, by
          rcases hinact with ⟨h0, rfl | rfl⟩ | ⟨h0, rfl | rfl⟩ <;>
            simpa [core, actSyn, updBlk, h0] using hxs⟩ := by
    intro s x b target hxs hinact
    have hpres : ∀ u : Blk, actSyn (updBlk x b u) = s := fun u => by
      rcases hinact with ⟨h0, rfl | rfl⟩ | ⟨h0, rfl | rfl⟩ <;>
        simpa [actSyn, updBlk, h0] using hxs
    rcases (hypercube_connected m).preconnected (x.2 b) target with ⟨w⟩
    have hlift : ∀ {u v : Blk}, (hypercube m).Walk u v →
        (GW.induce (core s)).Reachable ⟨updBlk x b u, hpres u⟩ ⟨updBlk x b v, hpres v⟩ := by
      intro u v q; induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u z v huz _ ih =>
        have hadj : (GW.induce (core s)).Adj ⟨updBlk x b u, hpres u⟩ ⟨updBlk x b z, hpres z⟩ :=
          Or.inr ⟨rfl, b, by simpa [updBlk] using huz, fun b' hb' => by simp [updBlk, hb']⟩
        exact (SimpleGraph.Adj.reachable hadj).trans ih
    have hself : updBlk x b (x.2 b) = x := by
      rcases x with ⟨t, f⟩; refine Prod.ext rfl (funext fun b' => ?_)
      dsimp [updBlk]; split_ifs with h <;> simp [h]
    have h0 := hlift w
    have hst : (⟨updBlk x b (x.2 b), hpres (x.2 b)⟩ : core s) = ⟨x, hxs⟩ := Subtype.ext hself
    rwa [hst] at h0
  have hcore_conn : ∀ s : Fin r → Bool, (GW.induce (core s)).Connected := by
    intro s
    have f02 : (0 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by simp)
    have f03 : (0 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by simp)
    have f10 : (1 : Fin 4) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have f12 : (1 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by simp)
    have f13 : (1 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by simp)
    have f20 : (2 : Fin 4) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have f21 : (2 : Fin 4) ≠ 1 := Fin.ne_of_val_ne (by simp)
    have f23 : (2 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by simp)
    have f30 : (3 : Fin 4) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have f31 : (3 : Fin 4) ≠ 1 := Fin.ne_of_val_ne (by simp)
    have f32 : (3 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by simp)
    let fhub : Fin 4 → Blk := fun b =>
      if b = 0 ∨ b = 2 then rep s else bitZero m
    have hhub0 : actSyn (false, fhub) = s := by
      dsimp only [actSyn, fhub]
      rw [if_pos rfl, if_pos (Or.inl rfl), if_neg (fun h => h.elim f10 f12),
        hrep_syn, hammingSyn_zero, bitXor_zero]
    have hhub1 : actSyn (true, fhub) = s := by
      dsimp only [actSyn, fhub]
      rw [if_neg Bool.noConfusion, if_pos (Or.inr rfl), if_neg (fun h => h.elim f30 f32),
        hrep_syn, hammingSyn_zero, bitXor_zero]
    have h01 : (GW.induce (core s)).Adj ⟨(false, fhub), hhub0⟩ ⟨(true, fhub), hhub1⟩ :=
      Or.inl ⟨by simp, rfl⟩
    have hto : ∀ v : core s, (GW.induce (core s)).Reachable v ⟨(false, fhub), hhub0⟩ := by
      rintro ⟨⟨t, f⟩, hv⟩
      cases t
      · let x₁ := updBlk (false, f) 2 (rep s)
        have hv' : actSyn (false, f) = s := hv
        have hx₁ : actSyn x₁ = s := by
          dsimp only [actSyn, x₁, updBlk] at hv' ⊢; rwa [if_neg f02, if_neg f12]
        have r1 := hwalk_blk s (false, f) 2 (rep s) hv (Or.inl ⟨rfl, Or.inl rfl⟩)
        let x₂ := updBlk x₁ 3 (bitZero m)
        have hx₂ : actSyn x₂ = s := by
          dsimp only [actSyn, x₂, updBlk] at hx₁ ⊢; rwa [if_neg f03, if_neg f13]
        have r2 := hwalk_blk s x₁ 3 (bitZero m) hx₁ (Or.inl ⟨rfl, Or.inr rfl⟩)
        let x₃ : W := (true, x₂.2)
        have hx₃ : actSyn x₃ = s := by
          dsimp only [actSyn, x₃, x₂, x₁, updBlk]
          rw [if_neg Bool.noConfusion, if_neg f23, if_pos rfl, if_pos rfl,
            hrep_syn, hammingSyn_zero, bitXor_zero]
        have r3 : (GW.induce (core s)).Adj ⟨x₂, hx₂⟩ ⟨x₃, hx₃⟩ :=
          Or.inl ⟨by simp [x₂, x₁, x₃, updBlk], rfl⟩
        let x₄ := updBlk x₃ 0 (rep s)
        have hx₄ : actSyn x₄ = s := by
          dsimp only [actSyn, x₄, updBlk] at hx₃ ⊢; rwa [if_neg f20, if_neg f30]
        have r4 := hwalk_blk s x₃ 0 (rep s) hx₃ (Or.inr ⟨rfl, Or.inl rfl⟩)
        let x₅ := updBlk x₄ 1 (bitZero m)
        have hx₅ : x₅ = (true, fhub) := by
          refine Prod.ext rfl (funext fun b => ?_)
          fin_cases b <;> rfl
        have r5 := hwalk_blk s x₄ 1 (bitZero m) hx₄ (Or.inr ⟨rfl, Or.inr rfl⟩)
        have r5' : (GW.induce (core s)).Reachable ⟨x₄, hx₄⟩ ⟨(true, fhub), hhub1⟩ := by
          convert r5 using 1; exact Subtype.ext hx₅.symm
        exact r1.trans (r2.trans ((SimpleGraph.Adj.reachable r3).trans
          (r4.trans (r5'.trans (SimpleGraph.Adj.reachable h01.symm)))))
      · let x₁ := updBlk (true, f) 0 (rep s)
        have hv' : actSyn (true, f) = s := hv
        have hx₁ : actSyn x₁ = s := by
          dsimp only [actSyn, x₁, updBlk] at hv' ⊢; rwa [if_neg f20, if_neg f30]
        have r1 := hwalk_blk s (true, f) 0 (rep s) hv (Or.inr ⟨rfl, Or.inl rfl⟩)
        let x₂ := updBlk x₁ 1 (bitZero m)
        have hx₂ : actSyn x₂ = s := by
          dsimp only [actSyn, x₂, updBlk] at hx₁ ⊢; rwa [if_neg f21, if_neg f31]
        have r2 := hwalk_blk s x₁ 1 (bitZero m) hx₁ (Or.inr ⟨rfl, Or.inr rfl⟩)
        let x₃ : W := (false, x₂.2)
        have hx₃ : actSyn x₃ = s := by
          dsimp only [actSyn, x₃, x₂, x₁, updBlk]
          rw [if_pos rfl, if_neg (Ne.symm f10), if_pos rfl, if_pos rfl,
            hrep_syn, hammingSyn_zero, bitXor_zero]
        have r3 : (GW.induce (core s)).Adj ⟨x₂, hx₂⟩ ⟨x₃, hx₃⟩ :=
          Or.inl ⟨by simp [x₂, x₁, x₃, updBlk], rfl⟩
        let x₄ := updBlk x₃ 2 (rep s)
        have hx₄ : actSyn x₄ = s := by
          dsimp only [actSyn, x₄, updBlk] at hx₃ ⊢; rwa [if_neg f02, if_neg f12]
        have r4 := hwalk_blk s x₃ 2 (rep s) hx₃ (Or.inl ⟨rfl, Or.inl rfl⟩)
        let x₅ := updBlk x₄ 3 (bitZero m)
        have hx₅ : x₅ = (false, fhub) := by
          refine Prod.ext rfl (funext fun b => ?_)
          fin_cases b <;> rfl
        have r5 := hwalk_blk s x₄ 3 (bitZero m) hx₄ (Or.inl ⟨rfl, Or.inr rfl⟩)
        have r5' : (GW.induce (core s)).Reachable ⟨x₄, hx₄⟩ ⟨(false, fhub), hhub0⟩ := by
          convert r5 using 1; exact Subtype.ext hx₅.symm
        exact r1.trans (r2.trans ((SimpleGraph.Adj.reachable r3).trans (r4.trans r5')))
    exact { preconnected := fun a b => (hto a).trans (hto b).symm
            nonempty := ⟨⟨(false, fhub), hhub0⟩⟩ }
  let leafBlk : (Fin r → Bool) → W → Fin 4 := fun s x =>
    if x.1 = false then (if bitVal (actSyn x) < bitVal s then 0 else 1)
    else (if bitVal (actSyn x) < bitVal s then 2 else 3)
  let leafPar : ∀ (s : Fin r → Bool) (x : W), x ∉ core s → core s := fun s x hx =>
    have hg : bitXor (actSyn x) s ≠ bitZero r := fun h0 => by
      have := congrArg (bitXor (actSyn x)) h0
      rw [bitXor_cancel_left, bitXor_zero] at this
      exact hx this.symm
    let b := leafBlk s x
    let y := updBlk x b (bitFlip (x.2 b) (decIdx (bitXor (actSyn x) s) hg))
    ⟨y, by
      have hcancel : ∀ a c : Fin r → Bool,
          bitXor (bitXor a (bitXor (bitXor a c) s)) c = s := fun a c => by
        funext j; dsimp [bitXor]; cases a j <;> cases c j <;> cases s j <;> rfl
      have hcancel2 : ∀ a c : Fin r → Bool,
          bitXor a (bitXor c (bitXor (bitXor a c) s)) = s := fun a c => by
        funext j; dsimp [bitXor]; cases a j <;> cases c j <;> cases s j <;> rfl
      have hact0 : ∀ (b₀ : Fin 4) (u : Blk), x.1 = false →
          actSyn (updBlk x b₀ u) =
            bitXor (hammingSyn r (if (0 : Fin 4) = b₀ then u else x.2 0))
              (hammingSyn r (if (1 : Fin 4) = b₀ then u else x.2 1)) := fun b₀ u h => by
        dsimp only [actSyn, updBlk]; rw [if_pos h]
      have hact1 : ∀ (b₀ : Fin 4) (u : Blk), ¬x.1 = false →
          actSyn (updBlk x b₀ u) =
            bitXor (hammingSyn r (if (2 : Fin 4) = b₀ then u else x.2 2))
              (hammingSyn r (if (3 : Fin 4) = b₀ then u else x.2 3)) := fun b₀ u h => by
        dsimp only [actSyn, updBlk]; rw [if_neg h]
      have hxs0 : x.1 = false → actSyn x =
          bitXor (hammingSyn r (x.2 0)) (hammingSyn r (x.2 1)) := fun h => if_pos h
      have hxs1 : ¬x.1 = false → actSyn x =
          bitXor (hammingSyn r (x.2 2)) (hammingSyn r (x.2 3)) := fun h => if_neg h
      change actSyn (updBlk x (leafBlk s x)
        (bitFlip (x.2 (leafBlk s x)) (decIdx (bitXor (actSyn x) s) hg))) = s
      dsimp only [leafBlk]
      by_cases hx1 : x.1 = false
      · rw [if_pos hx1]
        by_cases hlt : bitVal (actSyn x) < bitVal s
        · rw [if_pos hlt, hact0 0 _ hx1, if_pos rfl,
            if_neg (Fin.ne_of_val_ne (by simp) : (1 : Fin 4) ≠ 0), hdec_syn _ hg, hxs0 hx1]
          exact hcancel _ _
        · rw [if_neg hlt, hact0 1 _ hx1,
            if_neg (Fin.ne_of_val_ne (by simp) : (0 : Fin 4) ≠ 1), if_pos rfl, hdec_syn _ hg,
            hxs0 hx1]
          exact hcancel2 _ _
      · rw [if_neg hx1]
        by_cases hlt : bitVal (actSyn x) < bitVal s
        · rw [if_pos hlt, hact1 2 _ hx1, if_pos rfl,
            if_neg (Fin.ne_of_val_ne (by simp) : (3 : Fin 4) ≠ 2), hdec_syn _ hg, hxs1 hx1]
          exact hcancel _ _
        · rw [if_neg hlt, hact1 3 _ hx1,
            if_neg (Fin.ne_of_val_ne (by simp) : (2 : Fin 4) ≠ 3), if_pos rfl, hdec_syn _ hg,
            hxs1 hx1]
          exact hcancel2 _ _⟩
  have htree_ex : ∀ s : Fin r → Bool, ∃ Ts : SimpleGraph W,
      IsSpanningTree GW Ts ∧
      (∀ u v : W, Ts.Adj u v →
        (actSyn u = s ∧ actSyn v = s) ∨
        (∃ hu : u ∉ core s, v = (leafPar s u hu).1) ∨
        (∃ hv : v ∉ core s, u = (leafPar s v hv).1)) ∧
      (∀ v : W, IsInternalVertex Ts v → actSyn v = s) := by
    intro s
    let _ : Fintype (core s) := Fintype.ofFinite (core s)
    rcases exists_spanning_tree_of_connected (hcore_conn s) with ⟨Cs, hCs⟩
    have hne_s : (core s).Nonempty := let ⟨v⟩ := (hcore_conn s).nonempty; ⟨v.1, v.2⟩
    rcases isSpanningTree_attachLeaves (core s) hne_s Cs hCs (leafPar s)
      (fun x _ => hupd_adj x _ _) with ⟨Ts, hTs, hadj, hint⟩
    refine ⟨Ts, hTs, fun u v h => ?_, hint⟩
    rcases (hadj u v).1 h with ⟨hu, hv, _⟩ | h1 | h2
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  let eqIdx : Fin (2 ^ r) ≃ (Fin r → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_bool,
      Fintype.card_fin])).symm
  let fam : Fin (2 ^ r) → SimpleGraph W := fun i => Classical.choose (htree_ex (eqIdx i))
  have hfam := fun i => Classical.choose_spec (htree_ex (eqIdx i))
  have hdiff_blk : ∀ (s : Fin r → Bool) (x : W) (hx : x ∉ core s) (b : Fin 4),
      x.2 b ≠ (leafPar s x hx).1.2 b → b = leafBlk s x := by
    intro s x hx b hne
    by_contra hnb
    exact hne (by simp [leafPar, updBlk, hnb])
  have hex_diff : ∀ (s : Fin r → Bool) (x : W) (hx : x ∉ core s),
      x.2 (leafBlk s x) ≠ (leafPar s x hx).1.2 (leafBlk s x) := by
    intro s x hx h
    have hi := congrFun h (decIdx (bitXor (actSyn x) s) (fun h0 => by
      have := congrArg (bitXor (actSyn x)) h0
      rw [bitXor_cancel_left, bitXor_zero] at this; exact hx this.symm))
    simp [leafPar, updBlk, bitFlip] at hi
  have hleaf_clash : ∀ {s₁ s₂ : Fin r → Bool}, s₁ ≠ s₂ →
      ∀ (x₁ : W) (hx₁ : x₁ ∉ core s₁) (x₂ : W) (hx₂ : x₂ ∉ core s₂),
      s(x₁, (leafPar s₁ x₁ hx₁).1) ≠ s(x₂, (leafPar s₂ x₂ hx₂).1) := by
    intro s₁ s₂ hs x₁ hx₁ x₂ hx₂ heq
    let y₁ := (leafPar s₁ x₁ hx₁).1
    have hy₁ : actSyn y₁ = s₁ := (leafPar s₁ x₁ hx₁).2
    let y₂ := (leafPar s₂ x₂ hx₂).1
    have hy₂ : actSyn y₂ = s₂ := (leafPar s₂ x₂ hx₂).2
    rcases Sym2.eq_iff.1 heq with ⟨ex, ey⟩ | ⟨exy, eyx⟩
    · have hy12 : y₁ = y₂ := ey
      exact hs (hy₁.symm.trans (hy12 ▸ hy₂))
    · have h12 : x₁ = y₂ := exy
      have h21 : y₁ = x₂ := eyx
      have hb_eq : leafBlk s₁ x₁ = leafBlk s₂ x₂ := by
        have hd : x₂.2 (leafBlk s₁ x₁) ≠ y₂.2 (leafBlk s₁ x₁) := by
          rw [← h12, ← h21]; exact fun h => hex_diff s₁ x₁ hx₁ h.symm
        exact hdiff_blk s₂ x₂ hx₂ _ hd
      have hy1_fst : y₁.1 = x₂.1 := congrArg Prod.fst h21
      have ht_eq : x₁.1 = x₂.1 := hy1_fst
      have hsx₁ : actSyn x₁ = s₂ := h12.symm ▸ hy₂
      have hsx₂ : actSyn x₂ = s₁ := h21 ▸ hy₁
      have hne_val : bitVal s₁ ≠ bitVal s₂ := fun h => hs (bitVal_inj h)
      have hbv : (leafBlk s₁ x₁).1 = (leafBlk s₂ x₂).1 := congrArg Fin.val hb_eq
      dsimp only [leafBlk] at hbv
      rw [hsx₁, hsx₂, ← ht_eq] at hbv
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hng : ¬ bitVal s₂ < bitVal s₁ := by omega
        cases hx1 : x₁.1 <;> simp only [hx1, ↓reduceIte, Bool.true_eq_false, if_pos hlt,
          if_neg hng] at hbv <;> exact (by simp at hbv)
      · have hnl : ¬ bitVal s₁ < bitVal s₂ := by omega
        cases hx1 : x₁.1 <;> simp only [hx1, ↓reduceIte, Bool.true_eq_false, if_pos hgt,
          if_neg hnl] at hbv <;> exact (by simp at hbv)
  have hGW_cist : HasCISTs GW (2 ^ r) := by
    refine ⟨fam, (hasunuma_cist_iff GW fam).2 ⟨fun i => (hfam i).1, ?_, ?_⟩⟩
    · intro i j hij
      have hs : eqIdx i ≠ eqIdx j := fun h => hij (eqIdx.injective h)
      rw [SimpleGraph.disjoint_left]
      intro u v hi hj
      have hnorm : ∀ {s : Fin r → Bool} {a b : W},
          ((∃ ha : a ∉ core s, b = (leafPar s a ha).1) ∨
           (∃ hb : b ∉ core s, a = (leafPar s b hb).1)) →
          ∃ (x : W) (hx : x ∉ core s), s(a, b) = s(x, (leafPar s x hx).1) ∧
            actSyn a ≠ actSyn b := by
        intro s a b h
        rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · exact ⟨a, ha, rfl, fun e => ha (e.trans (leafPar s a ha).2)⟩
        · exact ⟨b, hb, Sym2.eq_swap, fun e => hb (e.symm.trans (leafPar s b hb).2)⟩
      rcases (hfam i).2.1 u v hi with ⟨hu1, hv1⟩ | hli
      · rcases (hfam j).2.1 u v hj with ⟨hu2, _⟩ | hlj
        · exact hs (hu1.symm.trans hu2)
        · rcases hnorm hlj with ⟨_, _, _, hne⟩; exact hne (hu1.trans hv1.symm)
      · rcases hnorm hli with ⟨x₁, hx₁, he₁, hne₁⟩
        rcases (hfam j).2.1 u v hj with ⟨hu2, hv2⟩ | hlj
        · exact hne₁ (hu2.trans hv2.symm)
        · rcases hnorm hlj with ⟨x₂, hx₂, he₂, _⟩
          exact hleaf_clash hs x₁ hx₁ x₂ hx₂ (he₁.symm.trans he₂)
    · intro i j hij v ⟨hi, hj⟩
      exact hij (eqIdx.injective (((hfam i).2.2 v hi).symm.trans ((hfam j).2.2 v hj)))
  exact (iso_hasCISTs hGW_iso).1 hGW_cist

/-- **Self-contained linear growth and unboundedness of CISTs in dual-cubes**:
(1) for every `r ≥ 1` and every `m ≥ 4 * 2 ^ r - 2`, `F_m` has `2 ^ r` CISTs;
(2) for every `k ≥ 1`, `F_m` has `k` CISTs for all `m ≥ 4 * 2 ^ k - 2`;
(3) for every `m ≥ 6`, `F_m` admits `k ≥ 2` CISTs with `m + 3 ≤ 8 * k`. -/
theorem dualCube_syndrome_cists_and_unbounded :
    (∀ r m : ℕ, 1 ≤ r → 4 * 2 ^ r - 2 ≤ m → HasCISTs (dualCube m) (2 ^ r)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 4 * 2 ^ k - 2 ≤ m → HasCISTs (dualCube m) k) ∧
    (∀ m : ℕ, 6 ≤ m → ∃ k : ℕ, 2 ≤ k ∧ m + 3 ≤ 8 * k ∧ HasCISTs (dualCube m) k) := by
  have h1 : ∀ r m : ℕ, 1 ≤ r → 4 * 2 ^ r - 2 ≤ m → HasCISTs (dualCube m) (2 ^ r) := by
    intro r m hr hm
    have hpow : 2 ≤ 2 ^ r := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hr)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    exact dualCube_cist_of_hypercube_cist n (2 ^ r) (by omega) hpow
      (hypercube_syndrome_cists r n hr (by omega))
  have hmono_k : ∀ {V : Type} {G : SimpleGraph V} {k₁ k₂ : ℕ},
      k₁ ≤ k₂ → HasCISTs G k₂ → HasCISTs G k₁ := by
    intro V G k₁ k₂ hle ⟨T, hsp, hdisj⟩
    exact ⟨fun i => T ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
      fun i => hsp ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
      fun i j hij => hdisj (fun e => hij (Fin.ext (by simpa using congrArg Fin.val e)))⟩
  refine ⟨h1, fun k hk m hm => ?_, fun m hm => ?_⟩
  · have hkle : k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
    exact hmono_k hkle (h1 k m hk hm)
  · have hex_r : ∀ d : ℕ, 2 ≤ d → ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r ≤ d ∧ d < 2 ^ (r + 1) := by
      intro d; induction d with
      | zero => intro h; omega
      | succ d ih =>
        intro hd
        by_cases hd2 : d = 1
        · subst hd2; exact ⟨1, le_rfl, by simp, by simp⟩
        · rcases ih (by omega) with ⟨r, hr, hlo, hhi⟩
          by_cases heq : d + 1 = 2 ^ (r + 1)
          · exact ⟨r + 1, by omega, by omega, by rw [heq, Nat.pow_succ]; omega⟩
          · exact ⟨r, hr, by omega, by omega⟩
    rcases hex_r ((m + 2) / 4) (by omega) with ⟨r, hr, hlo, hhi⟩
    refine ⟨2 ^ r, le_trans (by simp) (Nat.pow_le_pow_right (by omega) hr), ?_,
      h1 r m hr (by omega)⟩
    rw [Nat.pow_succ] at hhi; omega

/-! ## Section 8: Degree bounds, bipartite obstructions, explicit `Q_4`, and small dimensions -/

private lemma tree_card_edgeFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.edgeFinset.card + 1 = Fintype.card V := by
  have _ : Nonempty V := hT.connected.nonempty
  simpa [add_comm] using hT.card_edgeFinset

private lemma cist_sum_edges_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : HasCISTs G k) :
    k * (Fintype.card V - 1) ≤ G.edgeFinset.card := by
  classical
  rcases h with ⟨T, hT⟩
  rcases (hasunuma_cist_iff G T).1 hT with ⟨hsp, hedg, _⟩
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => (T i).edgeFinset) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun e hi hj => ?_
    induction e using Sym2.ind with
    | _ a b =>
      exact (hedg hij).le_bot ⟨SimpleGraph.mem_edgeFinset.1 hi,
        SimpleGraph.mem_edgeFinset.1 hj⟩
  have hsub : (Finset.univ : Finset (Fin k)).biUnion (fun i => (T i).edgeFinset) ⊆
      G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.1 he with ⟨i, _, hi⟩
    induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.2 ((hsp i).1 (SimpleGraph.mem_edgeFinset.1 hi))
  have hcard : ∀ i : Fin k, (T i).edgeFinset.card = Fintype.card V - 1 := fun i => by
    have := tree_card_edgeFinset (hsp i).2; omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hle
  simpa [hcard] using hle

private lemma hypercube_isRegular (n : ℕ) [DecidableRel (hypercube n).Adj] :
    (hypercube n).IsRegularOfDegree n := by
  classical
  intro u
  rw [← (hypercube n).card_neighborFinset_eq_degree u]
  have heq : (hypercube n).neighborFinset u = Finset.univ.image (bitFlip u) := by
    ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    exact ⟨fun h => let ⟨i, hi⟩ := hypercube_adj_iff_bitFlip.1 h; ⟨i, Finset.mem_univ i, hi.symm⟩,
      fun ⟨i, _, hi⟩ => hi ▸ hypercube_adj_bitFlip u i⟩
  rw [heq, Finset.card_image_of_injective _ fun i j hij => by
    by_contra hne
    have := congrFun hij i; dsimp [bitFlip] at this; rw [if_pos rfl, if_neg hne] at this;
      exact Bool.not_ne_self _ this, Finset.card_fin]

private lemma dualCube_isRegular {m : ℕ} (hm : 1 ≤ m) [DecidableRel (dualCube m).Adj] :
    (dualCube m).IsRegularOfDegree m := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  let M := cayleyClusterDual (Fin n → Bool) (hypercube n)
  have hM : M.IsRegularOfDegree (n + 1) := by
    rintro ⟨c, a, b⟩
    rw [← M.card_neighborFinset_eq_degree]
    cases c
    · let f : Option (Fin n) → Bool × (Fin n → Bool) × (Fin n → Bool) := fun o =>
        match o with | none => (true, a, b) | some i => (false, a, bitFlip b i)
      have heq : M.neighborFinset (false, a, b) = Finset.univ.image f := by
        ext ⟨cq, aq, bq⟩; rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        constructor
        · rintro (⟨_, rfl, h1, h2⟩ | ⟨hf, _, _, _⟩ | ⟨hc, h2⟩)
          · dsimp at h1 h2; subst h1
            rcases hypercube_adj_iff_bitFlip.1 h2 with ⟨i, rfl⟩
            exact ⟨some i, Finset.mem_univ _, rfl⟩
          · cases hf
          · dsimp at hc h2; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            cases cq <;> first | exact (hc rfl).elim | exact ⟨none, Finset.mem_univ _, rfl⟩
        · rintro ⟨none | i, _, h⟩ <;> rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
            rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨by simp, rfl⟩)
          · exact Or.inl ⟨rfl, rfl, rfl, hypercube_adj_bitFlip b i⟩
      have hinj : Function.Injective f := by
        rintro (none | i) (none | j) h
        · rfl
        · simp [f] at h
        · simp [f] at h
        · congr 1; by_contra hne
          have := congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 i
          dsimp [bitFlip] at this; rw [if_pos rfl, if_neg hne] at this;
            exact Bool.not_ne_self _ this
      rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
        Fintype.card_fin]
    · let f : Option (Fin n) → Bool × (Fin n → Bool) × (Fin n → Bool) := fun o =>
        match o with | none => (false, a, b) | some i => (true, bitFlip a i, b)
      have heq : M.neighborFinset (true, a, b) = Finset.univ.image f := by
        ext ⟨cq, aq, bq⟩; rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        constructor
        · rintro (⟨hf, _, _, _⟩ | ⟨_, rfl, h1, h2⟩ | ⟨hc, h2⟩)
          · cases hf
          · dsimp at h1 h2; subst h1
            rcases hypercube_adj_iff_bitFlip.1 h2 with ⟨i, rfl⟩
            exact ⟨some i, Finset.mem_univ _, rfl⟩
          · dsimp at hc h2; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            cases cq <;> first | exact (hc rfl).elim | exact ⟨none, Finset.mem_univ _, rfl⟩
        · rintro ⟨none | i, _, h⟩ <;> rcases Prod.mk.inj h with ⟨rfl, h'⟩ <;>
            rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨by simp, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hypercube_adj_bitFlip a i⟩)
      have hinj : Function.Injective f := by
        rintro (none | i) (none | j) h
        · rfl
        · simp [f] at h
        · simp [f] at h
        · congr 1; by_contra hne
          have := congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 i
          dsimp [bitFlip] at this; rw [if_pos rfl, if_neg hne] at this;
            exact Bool.not_ne_self _ this
      rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
        Fintype.card_fin]
  intro v
  have hd := (dualCubeIso n).symm.degree_eq v
  exact hd.symm.trans (hM _)

private lemma regular_cist_le_half_of_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hcard : d + 2 < Fintype.card V)
    (h : HasCISTs G k) : k ≤ d / 2 := by
  have hedge := cist_sum_edges_le h
  have hhs : 2 * G.edgeFinset.card = d * Fintype.card V := by
    have := G.sum_degrees_eq_twice_card_edges
    have hsum : (∑ v : V, G.degree v) = Fintype.card V * d := by
      simp [hreg.degree_eq]
    rw [← this, hsum, mul_comm]
  have hineq : 2 * (k * (Fintype.card V - 1)) ≤ d * Fintype.card V :=
    hhs ▸ Nat.mul_le_mul_left 2 hedge
  by_contra hgt
  have hk : d / 2 + 1 ≤ k := by omega
  have h2k : d + 1 ≤ 2 * k := by omega
  have hmul : (d + 1) * (Fintype.card V - 1) ≤ d * Fintype.card V := by
    calc (d + 1) * (Fintype.card V - 1)
        ≤ (2 * k) * (Fintype.card V - 1) := Nat.mul_le_mul_right _ h2k
      _ = 2 * (k * (Fintype.card V - 1)) := mul_assoc 2 k _
      _ ≤ d * Fintype.card V := hineq
  have hsub : d * (Fintype.card V - 1) + (Fintype.card V - 1) ≤ d * Fintype.card V := by
    simpa [add_mul, one_mul] using hmul
  have hd1 : d * Fintype.card V = d * (Fintype.card V - 1) + d := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, mul_add, mul_one]
  omega

/-- **Degree upper bounds for CISTs in hypercubes and dual-cubes**: for every `n ≥ 2`,
`HasCISTs (hypercube n) k → k ≤ n / 2`, and for every `m ≥ 2`,
`HasCISTs (dualCube m) k → k ≤ m / 2`. -/
theorem hypercube_and_dualCube_degree_bounds :
    (∀ n k : ℕ, 2 ≤ n → HasCISTs (hypercube n) k → k ≤ n / 2) ∧
    (∀ m k : ℕ, 2 ≤ m → HasCISTs (dualCube m) k → k ≤ m / 2) := by
  classical
  refine ⟨fun n k hn h => ?_, fun m k hm h => ?_⟩
  · by_cases hn2 : n = 2
    · subst hn2
      have hedge := cist_sum_edges_le h
      have hhs := (hypercube 2).sum_degrees_eq_twice_card_edges
      have hreg := hypercube_isRegular 2
      have hsum : (∑ v : Fin 2 → Bool, (hypercube 2).degree v) = 8 := by
        simp [hreg.degree_eq, Fintype.card_bool, Fintype.card_fin]
      have hcardV : Fintype.card (Fin 2 → Bool) = 4 := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcardV] at hedge; omega
    · refine regular_cist_le_half_of_card (hypercube_isRegular n) ?_ h
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h3 : ∀ t : ℕ, 3 ≤ t → t + 2 < 2 ^ t := by
        intro t; induction t with
        | zero => intro g; omega
        | succ t iht =>
          intro ht
          by_cases h3' : t = 2
          · subst h3'; simp
          · have := iht (by omega); rw [Nat.pow_succ]; omega
      exact h3 n (by omega)
  · refine regular_cist_le_half_of_card (dualCube_isRegular (by omega)) ?_ h
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h2 : ∀ t : ℕ, 2 ≤ t → t + 2 < 2 ^ (2 * t - 1) := by
      intro t; induction t with
      | zero => intro g; omega
      | succ t iht =>
        intro ht
        by_cases h2' : t = 1
        · subst h2'; simp
        · have ih := iht (by omega)
          have he : 2 * (t + 1) - 1 = (2 * t - 1) + 2 := by omega
          rw [he, Nat.pow_add]; omega
    exact h2 m hm

/-- **Balanced `(2 * r)`-regular bipartite degree-sum obstruction** (formalizing the bipartite
degree-sum criterion of Barabde, Mane, and Kandekar): for every finite `(2 * r)`-regular simple
graph `G` (`r ≥ 2`) admitting a balanced bipartition with `M` vertices in each color class, if
`2 ≤ M % r`, then `G` does not admit `r` completely independent spanning trees. -/
theorem bipartite_regular_cist_obstruction {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r M : ℕ} (hr : 2 ≤ r) (hreg : G.IsRegularOfDegree (2 * r))
    (side : V → Bool) (hbip : ∀ ⦃u v : V⦄, G.Adj u v → side u ≠ side v)
    (hbal₀ : (Finset.univ.filter fun v : V => side v = false).card = M)
    (hbal₁ : (Finset.univ.filter fun v : V => side v = true).card = M)
    (hrem : 2 ≤ M % r) : ¬ HasCISTs G r := by
  classical
  rintro ⟨T, hT⟩
  rcases (hasunuma_cist_iff G T).1 hT with ⟨hsp, hedg, hint⟩
  let A : Finset V := Finset.univ.filter fun v : V => side v = false
  have hcardV : Fintype.card V = 2 * M := by
    have hpart : (Finset.univ : Finset V) =
        A ∪ (Finset.univ.filter fun v : V => side v = true) := by
      ext v; cases side v <;> simp [A]
    have hd : Disjoint A (Finset.univ.filter fun v : V => side v = true) :=
      Finset.disjoint_left.2 fun v h1 h2 =>
        Bool.false_ne_true ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hd, hbal₀, hbal₁, two_mul]
  have hMpos : 1 ≤ M := by
    by_cases h0 : M = 0
    · simp [h0] at hrem
    · omega
  have hdeg_pos : ∀ (i : Fin r) (v : V), 1 ≤ (T i).degree v := by
    intro i v
    have hgt1 : 1 < Fintype.card V := by omega
    rcases Fintype.exists_ne_of_one_lt_card hgt1 v with ⟨w, hwv⟩
    rcases ((hsp i).2.connected.preconnected v w).exists_isPath with ⟨p, _⟩
    cases p with
    | nil => exact (hwv.symm rfl).elim
    | @cons v u w hvu _ =>
      rw [← (T i).card_neighborFinset_eq_degree v]
      exact Finset.card_pos.2 ⟨u, ((T i).mem_neighborFinset v u).2 hvu⟩
  have hdeg_sum_le : ∀ v : V, (∑ i : Fin r, (T i).degree v) ≤ 2 * r := by
    intro v
    have hpd : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun i => (T i).neighborFinset v) := fun i _ j _ hij =>
      Finset.disjoint_left.2 fun u hi hj =>
        (hedg hij).le_bot
          ⟨((T i).mem_neighborFinset v u).1 hi, ((T j).mem_neighborFinset v u).1 hj⟩
    have hsub : (Finset.univ : Finset (Fin r)).biUnion (fun i => (T i).neighborFinset v) ⊆
        G.neighborFinset v := fun u hu => by
      rcases Finset.mem_biUnion.1 hu with ⟨i, _, hi⟩
      exact (G.mem_neighborFinset v u).2 ((hsp i).1 (((T i).mem_neighborFinset v u).1 hi))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hpd, G.card_neighborFinset_eq_degree v, hreg v] at hle
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hle
  have hdeg_ub : ∀ (i : Fin r) (v : V), (T i).degree v ≤ r + 1 := by
    intro i v
    have h1 := hdeg_sum_le v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : r - 1 ≤ ∑ j ∈ Finset.univ.erase i, (T j).degree v := by
      have : ∑ j ∈ Finset.univ.erase i, 1 ≤ ∑ j ∈ Finset.univ.erase i, (T j).degree v :=
        Finset.sum_le_sum fun j _ => hdeg_pos j v
      simpa [Finset.card_erase_of_mem] using this
    omega
  have hbip_edges : ∀ i : Fin r, (∑ v ∈ A, (T i).degree v) = 2 * M - 1 := by
    intro i
    let B : Finset V := Finset.univ.filter fun v : V => side v = true
    have heq : (∑ v ∈ A, (T i).degree v) = (T i).edgeFinset.card := by
      have hbij : ((A.sigma fun v => (T i).neighborFinset v)).card = (T i).edgeFinset.card := by
        refine Finset.card_bij (fun p _ => s(p.1, p.2))
          (fun p hp => SimpleGraph.mem_edgeFinset.2
            (((T i).mem_neighborFinset p.1 p.2).1 (Finset.mem_sigma.1 hp).2))
          (fun p₁ hp₁ p₂ hp₂ he => ?_)
          (fun e he => ?_)
        · rcases Finset.mem_sigma.1 hp₁ with ⟨hA1, hN1⟩
          rcases Finset.mem_sigma.1 hp₂ with ⟨hA2, _⟩
          have hs1 : side p₁.1 = false := (Finset.mem_filter.1 hA1).2
          have hs2 : side p₂.1 = false := (Finset.mem_filter.1 hA2).2
          have hne : side p₁.1 ≠ side p₁.2 :=
            hbip ((hsp i).1 (((T i).mem_neighborFinset p₁.1 p₁.2).1 hN1))
          rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨_, e2⟩
          · exact Sigma.ext e1 (heq_of_eq e2)
          · have h12 : side p₁.2 = side p₂.1 := congrArg side e2
            exact (hne (hs1.trans (h12.trans hs2).symm)).elim
        · induction e using Sym2.ind with
          | _ u w =>
            have hadj : (T i).Adj u w := SimpleGraph.mem_edgeFinset.1 he
            have hne : side u ≠ side w := hbip ((hsp i).1 hadj)
            cases hsu : side u
            · exact ⟨⟨u, w⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hsu⟩,
                ((T i).mem_neighborFinset u w).2 hadj⟩, rfl⟩
            · have hsw : side w = false := by
                cases hw : side w <;> first | rfl | exact (hne (hsu.trans hw.symm)).elim
              exact ⟨⟨w, u⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ w, hsw⟩,
                ((T i).mem_neighborFinset w u).2 hadj.symm⟩, Sym2.eq_swap⟩
      have _ := B
      simpa [Finset.card_sigma, SimpleGraph.card_neighborFinset_eq_degree] using hbij
    have htc := tree_card_edgeFinset (hsp i).2
    rw [hcardV] at htc; omega
  let IA : Fin r → Finset V := fun i => A.filter fun v => IsInternalVertex (T i) v
  let q : ℕ := M / r
  have hMdiv : M = r * q + M % r := (Nat.div_add_mod M r).symm
  have hrem_lt : M % r < r := Nat.mod_lt M (by omega)
  have hIA_lb : ∀ i : Fin r, q + 1 ≤ (IA i).card := by
    intro i
    have hsum : (∑ v ∈ A, ((T i).degree v - 1)) = M - 1 := by
      have h1 : (∑ v ∈ A, (((T i).degree v - 1) + 1)) = ∑ v ∈ A, (T i).degree v :=
        Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hdeg_pos i v)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hbal₀,
        hbip_edges i] at h1
      omega
    have hsum_le : (∑ v ∈ A, ((T i).degree v - 1)) ≤ r * (IA i).card := by
      calc (∑ v ∈ A, ((T i).degree v - 1))
          ≤ ∑ v ∈ A, (if IsInternalVertex (T i) v then r else 0) := by
            refine Finset.sum_le_sum fun v _ => ?_
            split_ifs with hv
            · have := hdeg_ub i v; omega
            · rw [isInternalVertex_iff_two_le_degree] at hv
              have := hdeg_pos i v; omega
        _ = r * (IA i).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hM1 : M - 1 ≤ r * (IA i).card := hsum ▸ hsum_le
    by_contra hlt
    have hle : (IA i).card ≤ q := by omega
    have hmul : r * (IA i).card ≤ r * q := Nat.mul_le_mul_left r hle
    omega
  have hpd : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint IA :=
    fun i _ j _ hij =>
    Finset.disjoint_left.2 fun v hi hj =>
      hint hij v ⟨(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2⟩
  have hsub : (Finset.univ : Finset (Fin r)).biUnion IA ⊆ A := fun v hv => by
    rcases Finset.mem_biUnion.1 hv with ⟨i, _, hi⟩
    exact (Finset.mem_filter.1 hi).1
  have htot := Finset.card_le_card hsub
  rw [Finset.card_biUnion hpd, hbal₀] at htot
  have hlb : r * (q + 1) ≤ ∑ i : Fin r, (IA i).card := by
    have : (∑ _i : Fin r, (q + 1)) ≤ ∑ i : Fin r, (IA i).card :=
      Finset.sum_le_sum fun i _ => hIA_lb i
    simpa using this
  have : r * q + r ≤ r * q + M % r := by
    rw [mul_add, mul_one] at hlb; omega
  omega

private lemma pow_two_mod_ge_two_of_even_not_pow2 {r e : ℕ} (hr : 2 ≤ r) (he : 1 ≤ e)
    (hev : r % 2 = 0) (hnpow : ¬ ∃ t : ℕ, r = 2 ^ t) : 2 ≤ 2 ^ e % r := by
  have hmod_ne1 : 2 ^ e % r ≠ 1 := by
    intro h1
    have hdiv := (Nat.div_add_mod (2 ^ e) r).symm
    have h2e : 2 ^ e % 2 = 0 := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [Nat.pow_succ]; omega
    have hr2 : (r * (2 ^ e / r)) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
    omega
  have hmod_ne0 : 2 ^ e % r ≠ 0 := by
    intro h0
    have hdvd : r ∣ 2 ^ e := Nat.dvd_of_mod_eq_zero h0
    have hpow_of_dvd : ∀ (k d : ℕ), 1 ≤ d → d ∣ 2 ^ k → ∃ t : ℕ, d = 2 ^ t := by
      intro k; induction k with
      | zero =>
        intro d hd h1
        have hd1 : d = 1 := Nat.le_antisymm (Nat.le_of_dvd (by omega) h1) hd
        exact ⟨0, hd1⟩
      | succ k ih =>
        intro d hd h1
        by_cases hde : d % 2 = 0
        · obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
          rw [Nat.pow_succ'] at h1
          rcases ih d' (by omega) ((Nat.mul_dvd_mul_iff_left (by omega)).1 h1) with ⟨t, rfl⟩
          exact ⟨t + 1, by rw [Nat.pow_succ']⟩
        · have hcop : Nat.Coprime d 2 := by
            rw [Nat.coprime_two_right]; exact Nat.odd_iff.2 (by omega)
          rw [Nat.pow_succ] at h1
          exact ih d hd (hcop.dvd_of_dvd_mul_right h1)
    exact hnpow (hpow_of_dvd e r (by omega) hdvd)
  omega

private lemma hypercube_parity_balanced {n : ℕ} (hn : 1 ≤ n) :
    let par : (Fin n → Bool) → Bool := fun u => Finset.univ.fold xor false u
    (∀ ⦃u v : Fin n → Bool⦄, (hypercube n).Adj u v → par u ≠ par v) ∧
    (Finset.univ.filter fun u : Fin n → Bool => par u = false).card = 2 ^ (n - 1) ∧
    (Finset.univ.filter fun u : Fin n → Bool => par u = true).card = 2 ^ (n - 1) := by
  classical
  let _ : Std.Commutative (fun x y : Bool => xor x y) := ⟨Bool.xor_comm⟩
  let _ : Std.Associative (fun x y : Bool => xor x y) := ⟨Bool.xor_assoc⟩
  let par : (Fin n → Bool) → Bool := fun u => Finset.univ.fold xor false u
  have hpar_flip : ∀ (u : Fin n → Bool) (i : Fin n), par (bitFlip u i) = !(par u) := by
    intro u i
    have hins : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
      (Finset.insert_erase (Finset.mem_univ i)).symm
    have hrest : (Finset.univ.erase i).fold xor false (bitFlip u i) =
        (Finset.univ.erase i).fold xor false u :=
      Finset.fold_congr fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    dsimp [par]
    conv_lhs => rw [hins, Finset.fold_insert (Finset.notMem_erase i _), hrest]
    conv_rhs => rw [hins, Finset.fold_insert (Finset.notMem_erase i _)]
    simp only [bitFlip, ↓reduceIte]
    cases u i <;> cases Finset.fold xor false u (Finset.univ.erase i) <;> rfl
  let i₀ : Fin n := ⟨0, by omega⟩
  have heq_card : (Finset.univ.filter fun u : Fin n → Bool => par u = false).card =
      (Finset.univ.filter fun u : Fin n → Bool => par u = true).card := by
    refine Finset.card_bij (fun u _ => bitFlip u i₀)
      (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by simp [hpar_flip, (Finset.mem_filter.1 hu).2]⟩)
      (fun u₁ _ u₂ _ h => funext fun j => by
        have := congrFun h j; dsimp [bitFlip] at this
        revert this; split_ifs <;> cases u₁ j <;> cases u₂ j <;> simp)
      (fun v hv => ⟨bitFlip v i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by simp [hpar_flip, (Finset.mem_filter.1 hv).2]⟩,
        funext fun j => by dsimp [bitFlip]; split_ifs <;> simp⟩)
  have hsum : (Finset.univ.filter fun u : Fin n → Bool => par u = false).card +
      (Finset.univ.filter fun u : Fin n → Bool => par u = true).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun u h1 h2 =>
      Bool.false_ne_true ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))]
    have hu : (Finset.univ.filter fun u : Fin n → Bool => par u = false) ∪
        (Finset.univ.filter fun u : Fin n → Bool => par u = true) = Finset.univ := by
      ext u; cases par u <;> simp
    rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ']
  exact ⟨fun u v h => by
      rcases hypercube_adj_iff_bitFlip.1 h with ⟨i, rfl⟩
      change par u ≠ par (bitFlip u i); rw [hpar_flip]; cases par u <;> simp,
    by change (Finset.univ.filter fun u => par u = false).card = _; omega,
    by change (Finset.univ.filter fun u => par u = true).card = _; omega⟩

/-- **Even-dimensional hypercube and dual-cube bipartite obstructions**:
(1) for every `r ≥ 2` with `2 ≤ 2 ^ (2 * r - 1) % r` (including every `r ≥ 2` divisible by `3` and
every even non-power-of-`2` integer `r ≥ 6`), `¬ HasCISTs (hypercube (2 * r)) r`;
(2) for every `r ≥ 2` with `2 ≤ 2 ^ (4 * r - 2) % r` (including every `r ≥ 5` divisible by `5`,
every even non-power-of-`2` integer `r ≥ 6`, and `F_{10}, F_{12}, F_{14}, F_{18}, F_{20}, F_{22}`),
`¬ HasCISTs (dualCube (2 * r)) r`. -/
theorem even_hypercube_and_dualCube_obstructions :
    (∀ r : ℕ, 2 ≤ r → 2 ≤ 2 ^ (2 * r - 1) % r → ¬ HasCISTs (hypercube (2 * r)) r) ∧
    (∀ r : ℕ, 2 ≤ r → (3 ∣ r ∨ (r % 2 = 0 ∧ ¬ ∃ t : ℕ, r = 2 ^ t)) →
      ¬ HasCISTs (hypercube (2 * r)) r) ∧
    (∀ r : ℕ, 2 ≤ r → 2 ≤ 2 ^ (4 * r - 2) % r → ¬ HasCISTs (dualCube (2 * r)) r) ∧
    (∀ r : ℕ, 2 ≤ r → (5 ∣ r ∨ (r % 2 = 0 ∧ ¬ ∃ t : ℕ, r = 2 ^ t)) →
      ¬ HasCISTs (dualCube (2 * r)) r) ∧
    (¬ HasCISTs (dualCube 10) 5 ∧ ¬ HasCISTs (dualCube 12) 6 ∧ ¬ HasCISTs (dualCube 14) 7 ∧
     ¬ HasCISTs (dualCube 18) 9 ∧ ¬ HasCISTs (dualCube 20) 10 ∧ ¬ HasCISTs (dualCube 22) 11) := by
  classical
  have hQ : ∀ r : ℕ, 2 ≤ r → 2 ≤ 2 ^ (2 * r - 1) % r → ¬ HasCISTs (hypercube (2 * r)) r := by
    intro r hr hrem
    rcases hypercube_parity_balanced (n := 2 * r) (by omega) with ⟨hbip, hb0, hb1⟩
    exact bipartite_regular_cist_obstruction hr (hypercube_isRegular (2 * r)) _ hbip hb0 hb1 hrem
  have hF : ∀ r : ℕ, 2 ≤ r → 2 ≤ 2 ^ (4 * r - 2) % r → ¬ HasCISTs (dualCube (2 * r)) r := by
    intro r hr hrem
    rcases hypercube_parity_balanced (n := 2 * (2 * r) - 1) (by omega) with ⟨hbipQ, hb0, hb1⟩
    have hsub : dualCube (2 * r) ≤ hypercube (2 * (2 * r) - 1) :=
      fun _ _ ⟨p, hp, hq, _⟩ => ⟨p, hp, hq⟩
    have hsub_e : 2 * (2 * r) - 1 - 1 = 4 * r - 2 := by omega
    rw [hsub_e] at hb0 hb1
    exact bipartite_regular_cist_obstruction hr (dualCube_isRegular (by omega)) _
      (fun _ _ h => hbipQ (hsub h)) hb0 hb1 hrem
  have hpow2_mod3 : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.pow_add, mul_comm]
      rw [this, Nat.mul_mod, ih]
  have hpow2_mod5 : ∀ k : ℕ, 2 ^ (4 * k + 2) % 5 = 4 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have : 2 ^ (4 * (k + 1) + 2) = 16 * 2 ^ (4 * k + 2) := by
        rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, Nat.pow_add, mul_comm]
      rw [this, Nat.mul_mod, ih]
  have hQ_fam : ∀ r : ℕ, 2 ≤ r → (3 ∣ r ∨ (r % 2 = 0 ∧ ¬ ∃ t : ℕ, r = 2 ^ t)) →
      ¬ HasCISTs (hypercube (2 * r)) r := by
    intro r hr hcond
    refine hQ r hr ?_
    rcases hcond with ⟨c, rfl⟩ | ⟨hev, hnp⟩
    · have h3 : 2 ^ (2 * (3 * c) - 1) % 3 = 2 := by
        rw [show 2 * (3 * c) - 1 = 2 * (3 * c - 1) + 1 by omega]; exact hpow2_mod3 _
      have hdiv := (Nat.div_add_mod (2 ^ (2 * (3 * c) - 1)) (3 * c)).symm
      have : (2 ^ (2 * (3 * c) - 1) % (3 * c)) % 3 = 2 := by
        rwa [Nat.mod_mod_of_dvd _ ⟨c, rfl⟩]
      omega
    · exact pow_two_mod_ge_two_of_even_not_pow2 hr (by omega) hev hnp
  have hF_fam : ∀ r : ℕ, 2 ≤ r → (5 ∣ r ∨ (r % 2 = 0 ∧ ¬ ∃ t : ℕ, r = 2 ^ t)) →
      ¬ HasCISTs (dualCube (2 * r)) r := by
    intro r hr hcond
    refine hF r hr ?_
    rcases hcond with ⟨c, rfl⟩ | ⟨hev, hnp⟩
    · have h5 : 2 ^ (4 * (5 * c) - 2) % 5 = 4 := by
        rw [show 4 * (5 * c) - 2 = 4 * (5 * c - 1) + 2 by omega]; exact hpow2_mod5 _
      have hdiv := (Nat.div_add_mod (2 ^ (4 * (5 * c) - 2)) (5 * c)).symm
      have : (2 ^ (4 * (5 * c) - 2) % (5 * c)) % 5 = 4 := by
        rwa [Nat.mod_mod_of_dvd _ ⟨c, rfl⟩]
      omega
    · exact pow_two_mod_ge_two_of_even_not_pow2 hr (by omega) hev hnp
  have hrem_calc : ∀ a b : ℕ, 2 ≤ (2 ^ a) % b → 2 ≤ (2 ^ a) % b := fun _ _ h => h
  have _ := hrem_calc
  have hnot_pow : ∀ {r : ℕ}, 4 < r → r < 8 ∨ (8 < r ∧ r < 16) → ¬ ∃ t : ℕ, r = 2 ^ t := by
    rintro r hr4 hrange ⟨t, rfl⟩
    have hmono : ∀ t ≥ 4, 16 ≤ 2 ^ t := fun t ht =>
      le_trans (show 16 ≤ 2 ^ 4 by simp) (Nat.pow_le_pow_right (by omega) ht)
    by_cases ht4 : 4 ≤ t
    · have := hmono t ht4; omega
    · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
  have hpow_step : ∀ m k a : ℕ, 2 ^ a % m = 1 → ∀ q : ℕ, 2 ^ (a * q + k) % m = 2 ^ k % m := by
    intro m k a ha q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_right_comm, Nat.pow_add, Nat.mul_mod, ih, ha, mul_one, Nat.mod_mod]
  refine ⟨hQ, hQ_fam, hF, hF_fam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hF_fam 5 (by omega) (Or.inl ⟨1, rfl⟩)
  · exact hF_fam 6 (by omega) (Or.inr ⟨rfl, hnot_pow (by omega) (Or.inl (by omega))⟩)
  · refine hF 7 (by omega) ?_
    have h7 : 2 ^ (3 * 8 + 2) % 7 = 4 := hpow_step 7 2 3 rfl 8
    rw [show 4 * 7 - 2 = 3 * 8 + 2 from rfl, h7]; exact Nat.le_add_left 2 2
  · refine hF 9 (by omega) ?_
    have : 2 ^ (6 * 5 + 4) % 9 = 2 ^ 4 % 9 := hpow_step 9 4 6 rfl 5
    have h16 : 2 ^ 4 % 9 = 7 := rfl
    rw [show 4 * 9 - 2 = 6 * 5 + 4 from rfl, this, h16]; exact Nat.le_add_left 2 5
  · exact hF_fam 10 (by omega) (Or.inl ⟨2, rfl⟩)
  · refine hF 11 (by omega) ?_
    have h11 : 2 ^ (10 * 4 + 2) % 11 = 4 := hpow_step 11 2 10 rfl 4
    rw [show 4 * 11 - 2 = 10 * 4 + 2 from rfl, h11]; exact Nat.le_add_left 2 2

private def grayToFin4 (a b : Bool) : Fin 4 :=
  match a, b with
  | false, false => 0
  | false, true  => 1
  | true,  true  => 2
  | true,  false => 3

private def fin4ToGray (i : Fin 4) : Bool × Bool :=
  match i with
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, true)
  | 3 => (true, false)

private lemma fin4_cycle_adj (i j : Fin 4) :
    (j.1 = (i.1 + 1) % 4 ∨ i.1 = (j.1 + 1) % 4) →
    ((fin4ToGray i).1 ≠ (fin4ToGray j).1 ∧ (fin4ToGray i).2 = (fin4ToGray j).2) ∨
    ((fin4ToGray i).1 = (fin4ToGray j).1 ∧ (fin4ToGray i).2 ≠ (fin4ToGray j).2) := by
  fin_cases i <;> fin_cases j <;> simp [fin4ToGray]

/-- **Explicit `C_4 × C_4` staircase construction of two CISTs in `Q_4`, lifting to all `Q_n`
(`n ≥ 4`) and all `F_m` (`m ≥ 5`)** (providing a self-contained proof of Theorem 2 of Lalou,
Mbarek, Skender, and Togni via our main theorem). -/
theorem hypercube_ge_four_and_dualCube_ge_five_two_cists :
    HasCISTs (hypercube 4) 2 ∧
    (∀ n : ℕ, 4 ≤ n → HasCISTs (hypercube n) 2) ∧
    (∀ m : ℕ, 5 ≤ m → HasCISTs (dualCube m) 2) := by
  have hQ4 : HasCISTs (hypercube 4) 2 := by
    let G4 : SimpleGraph (Fin 4 × Fin 4) :=
      { Adj := fun p q =>
          ((q.1.1 = (p.1.1 + 1) % 4 ∨ p.1.1 = (q.1.1 + 1) % 4) ∧ p.2 = q.2) ∨
          (p.1 = q.1 ∧ (q.2.1 = (p.2.1 + 1) % 4 ∨ p.2.1 = (q.2.1 + 1) % 4))
        symm := ⟨fun _ _ h =>
          h.imp (fun ⟨g1, g2⟩ => ⟨g1.symm, g2.symm⟩) (fun ⟨g1, g2⟩ => ⟨g1.symm, g2.symm⟩)⟩
        loopless := ⟨fun ⟨a, b⟩ h => by
          rcases h with ⟨g, _⟩ | ⟨_, g⟩
          · fin_cases a <;> simp at g
          · fin_cases b <;> simp at g⟩ }
    have hsub_iso : ∃ e : (Fin 4 × Fin 4) ≃ (Fin 4 → Bool),
        ∀ p q : Fin 4 × Fin 4, G4.Adj p q → (hypercube 4).Adj (e p) (e q) := by
      let toQ : Fin 4 × Fin 4 → (Fin 4 → Bool) := fun ⟨a, b⟩ k =>
        match k with
        | 0 => (fin4ToGray a).1 | 1 => (fin4ToGray a).2
        | 2 => (fin4ToGray b).1 | 3 => (fin4ToGray b).2
      let ofQ : (Fin 4 → Bool) → Fin 4 × Fin 4 :=
        fun u => (grayToFin4 (u 0) (u 1), grayToFin4 (u 2) (u 3))
      refine ⟨{ toFun := toQ, invFun := ofQ,
                left_inv := fun ⟨a, b⟩ => by
                  fin_cases a <;> fin_cases b <;> rfl,
                right_inv := fun u => by
                  funext k; fin_cases k <;> dsimp [toQ, ofQ, grayToFin4, fin4ToGray] <;>
                    cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> rfl }, ?_⟩
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
      · rcases fin4_cycle_adj a₁ a₂ ha with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · exact ⟨0, g1, fun j hj => by fin_cases j <;> simp_all [toQ]⟩
        · exact ⟨1, g2, fun j hj => by fin_cases j <;> simp_all [toQ]⟩
      · rcases fin4_cycle_adj b₁ b₂ hb with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · exact ⟨2, g1, fun j hj => by fin_cases j <;> simp_all [toQ]⟩
        · exact ⟨3, g2, fun j hj => by fin_cases j <;> simp_all [toQ]⟩
    rcases hsub_iso with ⟨e, hmap⟩
    -- Diagonal staircase cores `I₀ = {(a, b) | (a - b) mod 4 ∈ {0, 1}}` and `I₁ = complement`!
    let d4 : Fin 4 × Fin 4 → ℕ := fun p => (p.1.1 + 4 - p.2.1) % 4
    let I₀ : Set (Fin 4 × Fin 4) := {p | d4 p < 2}
    let I₁ : Set (Fin 4 × Fin 4) := {p | 2 ≤ d4 p}
    let P₀ : Fin 8 → Fin 4 × Fin 4 :=
      fun k => ⟨⟨((k.1 + 1) / 2) % 4, Nat.mod_lt _ (by omega)⟩,
                ⟨(k.1 / 2) % 4, Nat.mod_lt _ (by omega)⟩⟩
    let P₁ : Fin 8 → Fin 4 × Fin 4 :=
      fun k => ⟨⟨((k.1 + 1) / 2 + 2) % 4, Nat.mod_lt _ (by omega)⟩,
                ⟨(k.1 / 2) % 4, Nat.mod_lt _ (by omega)⟩⟩
    have pathTree : ∀ (I : Set (Fin 4 × Fin 4)) (P : Fin 8 → Fin 4 × Fin 4),
        (∀ k : Fin 8, P k ∈ I) → Function.Injective P →
        (∀ p : Fin 4 × Fin 4, p ∈ I → ∃ k : Fin 8, P k = p) →
        (∀ k : Fin 8, (hk : k.1 + 1 < 8) → G4.Adj (P k) (P ⟨k.1 + 1, hk⟩)) →
        ∃ C : SimpleGraph I, IsSpanningTree (G4.induce I) C := by
      intro I P hmem hinj hsurj hstep
      let eqP : Fin 8 ≃ I :=
        Equiv.ofBijective (fun k => ⟨P k, hmem k⟩)
          ⟨fun a b h => hinj (congrArg Subtype.val h),
           fun ⟨p, hp⟩ => let ⟨k, hk⟩ := hsurj p hp; ⟨k, Subtype.ext hk⟩⟩
      let L8 : SimpleGraph (Fin 8) :=
        { Adj := fun a b => a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun a h => by omega⟩ }
      have hL8_conn : L8.Connected := by
        have h0 : ∀ n : ℕ, (hn : n < 8) → L8.Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
          intro n; induction n with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ n ih =>
            intro hn
            exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
        exact { preconnected := fun a b => (h0 a.1 a.2).symm.trans (h0 b.1 b.2)
                nonempty := ⟨0⟩ }
      have hL8_acyc : L8.IsAcyclic := by
        intro v p hcyc
        rcases Finset.exists_max_image p.support.toFinset (fun a : Fin 8 => a.1)
          ⟨v, List.mem_toFinset.2 p.start_mem_support⟩ with ⟨w, hwF, hmax⟩
        have hw := List.mem_toFinset.1 hwF
        have hrot := hcyc.rotate hw
        have hle : ∀ z ∈ (p.rotate w hw).support, z.1 ≤ w.1 := fun z hz =>
          hmax z (List.mem_toFinset.2 (mem_support_of_mem_rotate p hw hz))
        have hl3 := hrot.three_le_length
        cases hq : p.rotate w hw with
        | nil => simp [hq] at hl3
        | @cons w a _ hwa rest =>
          cases hr : rest.reverse with
          | nil =>
            have : rest.length = 0 := by simpa using congrArg SimpleGraph.Walk.length hr
            simp [hq, this] at hl3
          | @cons w b a hwb rtail =>
            have ha := hle a (by simp [hq, SimpleGraph.Walk.support_cons])
            have hb := hle b (by
              have : b ∈ rest.support := by
                rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hr]
                simp [SimpleGraph.Walk.support_cons]
              simp [hq, SimpleGraph.Walk.support_cons, this])
            have hab : a = b := Fin.ext (by dsimp [L8] at hwa hwb; omega)
            subst hab
            have hnd : rest.support.Nodup := by
              simpa [hq, SimpleGraph.Walk.support_cons] using hrot.support_nodup
            have hrev : (SimpleGraph.Walk.cons hwb rtail).support.Nodup := by
              have e1 : rest.support.reverse = (SimpleGraph.Walk.cons hwb rtail).support := by
                rw [← hr, SimpleGraph.Walk.support_reverse]
              exact e1 ▸ List.nodup_reverse.2 hnd
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hrev
            cases rtail with
            | nil =>
              have : rest.length = 1 := by simpa using congrArg SimpleGraph.Walk.length hr
              simp [hq, this] at hl3
            | @cons a _ a _ r2 => exact (List.nodup_cons.1 hrev.2).1 r2.end_mem_support
      let C : SimpleGraph I := SimpleGraph.comap eqP.symm L8
      let φ : L8 ≃g C := { toEquiv := eqP, map_rel_iff' := by intro a b; simp [C] }
      refine ⟨C, fun u v h => ?_, φ.isTree_iff.1 ⟨hL8_conn, hL8_acyc⟩⟩
      have hu : P (eqP.symm u) = u.1 := congrArg Subtype.val (eqP.apply_symm_apply u)
      have hv : P (eqP.symm v) = v.1 := congrArg Subtype.val (eqP.apply_symm_apply v)
      change G4.Adj u.1 v.1; rw [← hu, ← hv]
      rcases h with h1 | h2
      · have hk : (eqP.symm v) = ⟨(eqP.symm u).1 + 1, by rw [h1]; exact (eqP.symm v).2⟩ :=
          Fin.ext h1.symm
        rw [hk]; exact hstep (eqP.symm u) _
      · have hk : (eqP.symm u) = ⟨(eqP.symm v).1 + 1, by rw [h2]; exact (eqP.symm u).2⟩ :=
          Fin.ext h2.symm
        rw [hk]; exact (hstep (eqP.symm v) _).symm
    rcases pathTree I₀ P₀
      (fun k => by fin_cases k <;> simp [I₀, d4, P₀])
      (fun a b h => Fin.ext (by
        have h1 : (a.1 + 1) / 2 % 4 = (b.1 + 1) / 2 % 4 := by
          simpa [P₀] using congrArg (fun p => p.1.1) h
        have h2 : a.1 / 2 % 4 = b.1 / 2 % 4 := by simpa [P₀] using congrArg (fun p => p.2.1) h
        have := a.2; have := b.2; omega))
      (fun ⟨a, b⟩ hp => by
        have hlt : (a.1 + 4 - b.1) % 4 < 2 := hp
        have := a.2; have := b.2
        refine ⟨⟨2 * b.1 + (a.1 + 4 - b.1) % 4, by omega⟩, ?_⟩
        exact Prod.ext (Fin.ext (by dsimp [P₀]; omega)) (Fin.ext (by dsimp [P₀]; omega)))
      (fun k hk => by
        by_cases he : k.1 % 2 = 0
        · left; exact ⟨Or.inl (by dsimp [P₀]; omega), Fin.ext (by dsimp [P₀]; omega)⟩
        · right; exact ⟨Fin.ext (by dsimp [P₀]; omega), Or.inl (by dsimp [P₀]; omega)⟩)
      with ⟨C₀, hC₀⟩
    rcases pathTree I₁ P₁
      (fun k => by fin_cases k <;> simp [I₁, d4, P₁])
      (fun a b h => Fin.ext (by
        have h1 : ((a.1 + 1) / 2 + 2) % 4 = ((b.1 + 1) / 2 + 2) % 4 := by
          simpa [P₁] using congrArg (fun p => p.1.1) h
        have h2 : a.1 / 2 % 4 = b.1 / 2 % 4 := by simpa [P₁] using congrArg (fun p => p.2.1) h
        have := a.2; have := b.2; omega))
      (fun ⟨a, b⟩ hp => by
        have hge : 2 ≤ (a.1 + 4 - b.1) % 4 := hp
        have := a.2; have := b.2
        refine ⟨⟨2 * b.1 + ((a.1 + 4 - b.1) % 4 - 2), by omega⟩, ?_⟩
        exact Prod.ext (Fin.ext (by dsimp [P₁]; omega)) (Fin.ext (by dsimp [P₁]; omega)))
      (fun k hk => by
        by_cases he : k.1 % 2 = 0
        · left; exact ⟨Or.inl (by dsimp [P₁]; omega), Fin.ext (by dsimp [P₁]; omega)⟩
        · right; exact ⟨Fin.ext (by dsimp [P₁]; omega), Or.inl (by dsimp [P₁]; omega)⟩)
      with ⟨C₁, hC₁⟩
    let par₀ : ∀ p : Fin 4 × Fin 4, p ∉ I₀ → I₀ := fun ⟨a, b⟩ hp =>
      ⟨(⟨(if d4 (a, b) = 2 then a.1 + 3 else a.1 + 1) % 4,
         Nat.mod_lt _ (Nat.succ_pos 3)⟩, b), by
        change ¬ d4 (a, b) < 2 at hp
        change d4 _ < 2; dsimp only [d4] at hp ⊢; have := a.2; have := b.2; split_ifs <;> omega⟩
    let par₁ : ∀ p : Fin 4 × Fin 4, p ∉ I₁ → I₁ := fun ⟨a, b⟩ hp =>
      ⟨(a, ⟨(if d4 (a, b) = 0 then b.1 + 1 else b.1 + 3) % 4,
         Nat.mod_lt _ (Nat.succ_pos 3)⟩), by
        change ¬ 2 ≤ d4 (a, b) at hp
        change 2 ≤ d4 _; dsimp only [d4] at hp ⊢; have := a.2; have := b.2; split_ifs <;> omega⟩
    rcases isSpanningTree_attachLeaves I₀ ⟨(0, 0), by simp [I₀, d4]⟩ C₀ hC₀ par₀
      (fun ⟨a, b⟩ hp => by
        change ¬ d4 (a, b) < 2 at hp
        left; refine ⟨?_, rfl⟩; dsimp only [par₀, d4]; have := a.2; have := b.2;
          split_ifs <;> omega)
      with ⟨T₀, hT₀, hadj₀, hint₀⟩
    rcases isSpanningTree_attachLeaves I₁ ⟨(2, 0), by simp [I₁, d4]⟩ C₁ hC₁ par₁
      (fun ⟨a, b⟩ hp => by
        change ¬ 2 ≤ d4 (a, b) at hp
        right; refine ⟨rfl, ?_⟩; dsimp only [par₁, d4]; have := a.2; have := b.2;
          split_ifs <;> omega)
      with ⟨T₁, hT₁, hadj₁, hint₁⟩
    have hdisj01 : Disjoint T₀ T₁ := by
      rw [SimpleGraph.disjoint_left]
      intro p q h0 h1
      have h0_fst : (p ∈ I₀ ∧ q ∈ I₀) ∨ (p.2 = q.2 ∧ p.1 ≠ q.1) := by
        rcases (hadj₀ p q).1 h0 with ⟨hp, hq, _⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩
        · exact Or.inl ⟨hp, hq⟩
        · right; rcases p with ⟨a, b⟩; refine ⟨rfl, fun he => ?_⟩
          have h1 := congrArg Fin.val he; dsimp only [par₀, d4] at h1; have := a.2;
            split_ifs at h1 <;> omega
        · right; rcases q with ⟨a, b⟩; refine ⟨rfl, fun he => ?_⟩
          have h1 := congrArg Fin.val he; dsimp only [par₀, d4] at h1; have := a.2;
            split_ifs at h1 <;> omega
      have h1_snd : (p ∈ I₁ ∧ q ∈ I₁) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := by
        rcases (hadj₁ p q).1 h1 with ⟨hp, hq, _⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩
        · exact Or.inl ⟨hp, hq⟩
        · right; rcases p with ⟨a, b⟩; refine ⟨rfl, fun he => ?_⟩
          have h1 := congrArg Fin.val he; dsimp only [par₁, d4] at h1; have := b.2;
            split_ifs at h1 <;> omega
        · right; rcases q with ⟨a, b⟩; refine ⟨rfl, fun he => ?_⟩
          have h1 := congrArg Fin.val he; dsimp only [par₁, d4] at h1; have := b.2;
            split_ifs at h1 <;> omega
      rcases h0_fst with ⟨hp0, hq0⟩ | ⟨hb, hna⟩ <;> rcases h1_snd with ⟨hp1, hq1⟩ | ⟨ha, hnb⟩
      · change d4 p < 2 at hp0; change 2 ≤ d4 p at hp1; omega
      · -- `p, q ∈ I₀` with `p.1 = q.1` contradicts `(p ∈ I₁ ∨ q ∈ I₁)` for `T₁` leaf edge!
        rcases (hadj₁ p q).1 h1 with ⟨hp1, _, _⟩ | ⟨hnp1, rfl⟩ | ⟨hnq1, rfl⟩
        · change d4 p < 2 at hp0; change 2 ≤ d4 p at hp1; omega
        · have hq1 : (par₁ p hnp1).1 ∈ I₁ := (par₁ p hnp1).2
          change d4 _ < 2 at hq0; change 2 ≤ d4 _ at hq1; omega
        · have hp1 : (par₁ q hnq1).1 ∈ I₁ := (par₁ q hnq1).2
          change d4 _ < 2 at hp0; change 2 ≤ d4 _ at hp1; omega
      · rcases (hadj₀ p q).1 h0 with ⟨hp0, _, _⟩ | ⟨hnp0, rfl⟩ | ⟨hnq0, rfl⟩
        · change d4 p < 2 at hp0; change 2 ≤ d4 p at hp1; omega
        · have hq0 : (par₀ p hnp0).1 ∈ I₀ := (par₀ p hnp0).2
          change d4 _ < 2 at hq0; change 2 ≤ d4 _ at hq1; omega
        · have hp0 : (par₀ q hnq0).1 ∈ I₀ := (par₀ q hnq0).2
          change d4 _ < 2 at hp0; change 2 ≤ d4 _ at hp1; omega
      · exact hna ha
    let fam : Fin 2 → SimpleGraph (Fin 4 → Bool) := fun i =>
      SimpleGraph.comap e.symm (if i = 0 then T₀ else T₁)
    refine ⟨fam, (hasunuma_cist_iff _ fam).2 ⟨fun i => ?_, ?_, ?_⟩⟩
    · let S := if i = 0 then T₀ else T₁
      have hS : IsSpanningTree G4 S := by
        fin_cases i
        · simpa [S] using hT₀
        · simpa [S] using hT₁
      let φ : S ≃g fam i := { toEquiv := e, map_rel_iff' := by intro x y; simp [fam, S] }
      refine ⟨fun x y h => ?_, φ.isTree_iff.1 hS.2⟩
      have := hmap (e.symm x) (e.symm y) (hS.1 h)
      simpa [Equiv.apply_symm_apply] using this
    · intro i j hij
      rw [SimpleGraph.disjoint_left]; intro x y hi hj
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hdisj01.le_bot ⟨hi, hj⟩
      · exact hdisj01.symm.le_bot ⟨hi, hj⟩
      · exact hij rfl
    · intro i j hij v ⟨hi, hj⟩
      have hpull : ∀ idx : Fin 2, IsInternalVertex (fam idx) v →
          IsInternalVertex (if idx = 0 then T₀ else T₁) (e.symm v) :=
        fun _ ⟨a, b, hab, g1, g2⟩ =>
          ⟨e.symm a, e.symm b, fun h => hab (e.symm.injective h), g1, g2⟩
      have gi := hpull i hi; have gj := hpull j hj
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · have m0 : d4 (e.symm v) < 2 := hint₀ _ gi
        have m1 : 2 ≤ d4 (e.symm v) := hint₁ _ gj
        omega
      · have m1 : 2 ≤ d4 (e.symm v) := hint₁ _ gi
        have m0 : d4 (e.symm v) < 2 := hint₀ _ gj
        omega
      · exact hij rfl
  have hQn : ∀ n : ℕ, 4 ≤ n → HasCISTs (hypercube n) 2 :=
    fun n hn => hypercube_cist_monotone (by omega) hn (by omega) hQ4
  have hFm : ∀ m : ℕ, 5 ≤ m → HasCISTs (dualCube m) 2 := fun m hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    exact dualCube_cist_of_hypercube_cist n 2 (by omega) le_rfl (hQn n (by omega))
  exact ⟨hQ4, hQn, hFm⟩

/-- **Exact maximum CIST multiplicity on `Q_1, ..., Q_6`, `F_1, F_2, F_3`, and `F_5`**:
`cist(Q_1) = cist(Q_2) = cist(Q_3) = 1`, `cist(Q_4) = cist(Q_5) = cist(Q_6) = 2` (since the
bipartite obstruction rules out `k = 3` on `Q_6`), `cist(F_1) = cist(F_2) = cist(F_3) = 1`, and
`cist(F_5) = 2`. -/
theorem exact_small_cist_classification :
    (∀ n ∈ ({1, 2, 3} : Set ℕ), ∀ k : ℕ, 1 ≤ k → (HasCISTs (hypercube n) k ↔ k = 1)) ∧
    (∀ n ∈ ({4, 5, 6} : Set ℕ), ∀ k : ℕ, 1 ≤ k → (HasCISTs (hypercube n) k ↔ k ≤ 2)) ∧
    (∀ m ∈ ({1, 2, 3} : Set ℕ), ∀ k : ℕ, 1 ≤ k → (HasCISTs (dualCube m) k ↔ k = 1)) ∧
    (∀ k : ℕ, 1 ≤ k → (HasCISTs (dualCube 5) k ↔ k ≤ 2)) := by
  rcases hypercube_and_dualCube_degree_bounds with ⟨hQdeg, hFdeg⟩
  rcases hypercube_ge_four_and_dualCube_ge_five_two_cists with ⟨_, hQ2, hF2⟩
  rcases even_hypercube_and_dualCube_obstructions with ⟨_, hQobs, _, _, _⟩
  have hmono_k : ∀ {V : Type} {G : SimpleGraph V} {k₁ k₂ : ℕ},
      k₁ ≤ k₂ → HasCISTs G k₂ → HasCISTs G k₁ := by
    intro V G k₁ k₂ hle ⟨T, hsp, hdisj⟩
    exact ⟨fun i => T ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
      fun i => hsp ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
      fun i j hij => hdisj (fun e => hij (Fin.ext (by simpa using congrArg Fin.val e)))⟩
  have hF1_not : ∀ k : ℕ, 2 ≤ k → ¬ HasCISTs (dualCube 1) k := by
    intro k hk h
    have hiso : hypercube 1 ≃g dualCube 1 :=
      { toEquiv := Equiv.refl (Fin 1 → Bool)
        map_rel_iff' := by
          intro u v; constructor
          · rintro ⟨p, hp, hq, _⟩; exact ⟨p, hp, hq⟩
          · rintro ⟨p, hp, hq⟩
            exact ⟨p, hp, hq, Or.inr (Or.inr (by have := p.2; omega))⟩ }
    exact hypercube_one_not_two_cists hk ((iso_hasCISTs hiso).2 h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn k hk
    rcases hn with rfl | rfl | rfl
    · exact ⟨fun h => Classical.byContradiction fun hne =>
        hypercube_one_not_two_cists (by omega) h,
        fun h => h ▸ hasCISTs_one_of_connected (hypercube_connected 1)⟩
    · exact ⟨fun h => by have := hQdeg 2 k le_rfl h; omega,
        fun h => h ▸ hasCISTs_one_of_connected (hypercube_connected 2)⟩
    · exact ⟨fun h => by have := hQdeg 3 k (by omega) h; omega,
        fun h => h ▸ hasCISTs_one_of_connected (hypercube_connected 3)⟩
  · intro n hn k hk
    rcases hn with rfl | rfl | rfl
    · exact ⟨fun h => hQdeg 4 k (by omega) h, fun h => hmono_k h (hQ2 4 le_rfl)⟩
    · exact ⟨fun h => hQdeg 5 k (by omega) h, fun h => hmono_k h (hQ2 5 (by omega))⟩
    · refine ⟨fun h => ?_, fun h => hmono_k h (hQ2 6 (by omega))⟩
      by_contra hgt
      exact hQobs 3 (by omega) (Or.inl ⟨1, rfl⟩) (hmono_k (by omega) h)
  · intro m hm k hk
    rcases hm with rfl | rfl | rfl
    · exact ⟨fun h => Classical.byContradiction fun hne => hF1_not k (by omega) h,
        fun h => h ▸ hasCISTs_one_of_connected (dualCube_connected le_rfl)⟩
    · exact ⟨fun h => by have := hFdeg 2 k le_rfl h; omega,
        fun h => by subst h; exact hasCISTs_one_of_connected (dualCube_connected (by omega))⟩
    · exact ⟨fun h => by have := hFdeg 3 k (by omega) h; omega,
        fun h => by subst h; exact hasCISTs_one_of_connected (dualCube_connected (by omega))⟩
  · intro k hk
    exact ⟨fun h => hFdeg 5 k (by omega) h, fun h => hmono_k h (hF2 5 le_rfl)⟩

end Arxiv260725917

end
