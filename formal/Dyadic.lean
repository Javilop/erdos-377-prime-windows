module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.ModEq

/-! Finite bounds for padded half-period windows, with independent phases at
every scale. All intervals counted here are sets of integer cell indices. -/

public section

namespace HalfWindows

open Finset

/-- At scale i use a circular interval of 2^i + 2*C residues modulo
2^(i+1). The shift sets the origin of the already padded interval. -/
@[expose] def Pass (k C : ℕ) (shift : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ i < k, (x + shift i) % 2^(i+1) < 2^i + 2*C

private theorem residue_inj {x y m a : ℕ} (hx : x < m) (hy : y < m)
    (h : (x + a) % m = (y + a) % m) : x = y := by
  have he : x ≡ y [MOD m] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl a) h
  change x % m = y % m at he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he

/-- Each extra half-period costs at most 2*C integer cells. -/
theorem dyadic_bound (k C : ℕ) (shift : ℕ → ℕ)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x < 2^k)
    (hp : ∀ x ∈ S, Pass k C shift x) :
    S.card ≤ 1 + 2*C*k := by
  induction k generalizing S with
  | zero =>
    simpa using (card_le_card (t := range (2^0))
      (s := S) (fun x hx => mem_range.mpr (hS x hx)))
  | succ k ih =>
    let m := 2^k
    let r := fun x => (x + shift k) % 2^(k+1)
    let low := fun x => r x < m
    let A := S.filter low
    let B := S.filter (fun x => ¬low x)
    let f := fun x => x % m
    have hm : 0 < m := Nat.two_pow_pos k
    have dvd : m ∣ 2^(k+1) := Nat.pow_dvd_pow 2 (Nat.le_succ k)
    have hA : A.card ≤ 1 + 2*C*k := by
      have inj : Set.InjOn f (↑A : Set ℕ) := by
        intro x hx y hy he
        obtain ⟨xs, xr⟩ := mem_filter.mp hx
        obtain ⟨ys, yr⟩ := mem_filter.mp hy
        have h : (x + shift k) % m = (y + shift k) % m :=
          Nat.ModEq.add_right (shift k) (show x ≡ y [MOD m] from he)
        rw [← Nat.mod_mod_of_dvd _ dvd, ← Nat.mod_mod_of_dvd (y + shift k) dvd,
          Nat.mod_eq_of_lt (show r x < m from xr),
          Nat.mod_eq_of_lt (show r y < m from yr)] at h
        exact residue_inj (hS x xs) (hS y ys) h
      rw [← card_image_iff.mpr inj]
      apply ih
      · intro x hx
        obtain ⟨z, _, rfl⟩ := mem_image.mp hx
        exact Nat.mod_lt z hm
      · intro x hx i hi
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        have h : f z ≡ z [MOD 2^(i+1)] :=
          Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 hi)
        change (f z + shift i) % 2^(i+1) < _
        rw [show (f z + shift i) % 2^(i+1) = (z + shift i) % 2^(i+1)
          from h.add_right (shift i)]
        exact hp z (mem_filter.mp hz).1 i (Nat.lt_succ_of_lt hi)
    have hB : B.card ≤ 2*C := by
      rw [← card_range (2*C)]
      apply card_le_card_of_injOn (fun x => r x - m)
      · intro x hx
        obtain ⟨xs, xr⟩ := mem_filter.mp hx
        change ¬ r x < m at xr
        have h : r x < m + 2*C := hp x xs k (Nat.lt_succ_self k)
        apply mem_range.mpr
        change r x - m < 2*C
        omega
      · intro x hx y hy he
        obtain ⟨xs, xr⟩ := mem_filter.mp hx
        obtain ⟨ys, yr⟩ := mem_filter.mp hy
        change ¬ r x < m at xr
        change ¬ r y < m at yr
        change r x - m = r y - m at he
        exact residue_inj (hS x xs) (hS y ys) (show r x = r y by omega)
    have hs : A.card + B.card = S.card := card_filter_add_card_filter_not low
    rw [Nat.mul_succ]
    omega

private theorem fibre_bound (S T : Finset ℕ) (g : ℕ → ℕ) (R : ℕ)
    (ht : ∀ x ∈ S, g x ∈ T)
    (hf : ∀ t ∈ T, ∀ A : Finset ℕ, (∀ x ∈ A, x ∈ S ∧ g x = t) → A.card ≤ R) :
    S.card ≤ T.card * R := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => notMem_empty _ (ht x hx))
    simp [this]
  | @insert t T ht' ih =>
    let A := S.filter (fun x => g x = t)
    let B := S.filter (fun x => ¬g x = t)
    have hA := hf t (mem_insert_self _ _) A (fun _ hx => mem_filter.mp hx)
    have hB : B.card ≤ T.card * R := by
      apply ih
      · intro x hx
        obtain ⟨hs, hn⟩ := mem_filter.mp hx
        exact (mem_insert.mp (ht x hs)).resolve_left hn
      · intro u hu D hD
        apply hf u (mem_insert_of_mem hu) D
        intro x hx
        obtain ⟨hb, he⟩ := hD x hx
        exact ⟨(mem_filter.mp hb).1, he⟩
    have hs : A.card + B.card = S.card :=
      card_filter_add_card_filter_not (fun x => g x = t)
    rw [card_insert_of_notMem ht', Nat.succ_mul]
    omega

/-- At each good level j, and independently in each parent u,
all occupied digits in base 2^k pass the k shifted residue tests. -/
@[expose] def Blocks (S : Finset ℕ) (k C J : ℕ) (good : ℕ → Bool) : Prop :=
  ∀ j < J, good j = true → ∀ u : ℕ, ∃ shift : ℕ → ℕ,
    ∀ x ∈ S, x / (2^k)^(j+1) = u →
      Pass k C shift (x / (2^k)^j % 2^k)

/-- Distinct occupied parent indices after coarsening j times. -/
@[expose] def parents (S : Finset ℕ) (k j : ℕ) : Finset ℕ :=
  S.image (fun x => x / (2^k)^j)

/-- Number of good levels in the first J levels. -/
@[expose] def goodCount (good : ℕ → Bool) (J : ℕ) : ℕ :=
  ((range J).filter (fun j => good j = true)).card

private theorem next_level (S : Finset ℕ) (k C j : ℕ) (good : ℕ → Bool)
    (h : Blocks S k C (j+1) good) :
    (parents S k j).card ≤ (parents S k (j+1)).card *
      (if good j then 1 + 2*C*k else 2^k) := by
  apply fibre_bound _ _ (fun x => x / 2^k)
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨z, hz, by rw [Nat.div_div_eq_div_mul, pow_succ]⟩
  · intro u _ A hA
    have inj : Set.InjOn (fun x : ℕ => x % 2^k) (↑A : Set ℕ) := by
      intro x hx y hy he
      have hq : x / 2^k = y / 2^k := (hA x hx).2.trans (hA y hy).2.symm
      change x % 2^k = y % 2^k at he
      have hxy := Nat.mod_add_div x (2^k)
      rw [he, hq, Nat.mod_add_div] at hxy
      exact hxy.symm
    rw [← card_image_iff.mpr inj]
    have hr : ∀ x ∈ A.image (fun x => x % 2^k), x < 2^k := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      exact Nat.mod_lt _ (Nat.two_pow_pos k)
    split
    · rename_i hg
      obtain ⟨shift, hs⟩ := h j (Nat.lt_succ_self j) hg u
      apply dyadic_bound k C shift _ hr
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      obtain ⟨hp, hq⟩ := hA z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      apply hs y hy
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact hq
    · exact (card_le_card (t := range (2^k)) (fun x hx => mem_range.mpr (hr x hx))).trans
        (card_range _).le

/-- A good block contributes at most 1 + 2*C*k choices, and any other
block contributes at most 2^k. Phases may vary with the entire prefix. -/
theorem iterated_bound (S : Finset ℕ) (k C J : ℕ) (good : ℕ → Bool)
    (h : Blocks S k C J good) :
    S.card ≤ (parents S k J).card *
      ((1 + 2*C*k)^(goodCount good J) * (2^k)^(J - goodCount good J)) := by
  induction J with
  | zero => simp [parents, goodCount]
  | succ J ih =>
    have h' : Blocks S k C J good := by
      intro j hj
      exact h j (Nat.lt_succ_of_lt hj)
    have prev := (ih h').trans
      (Nat.mul_le_mul_right _ (next_level S k C J good h))
    have hg : goodCount good J ≤ J :=
      (card_filter_le _ _).trans (card_range _).le
    cases hj : good J with
    | true =>
      have hn : goodCount good (J+1) = goodCount good J + 1 := by
        simp [goodCount, range_add_one, filter_insert, hj]
      rw [hn, Nat.add_sub_add_right, pow_succ]
      simp only [hj, ↓reduceIte] at prev
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using prev
    | false =>
      have hn : goodCount good (J+1) = goodCount good J := by
        simp [goodCount, range_add_one, filter_insert, hj]
      rw [hn, show J + 1 - goodCount good J = (J - goodCount good J) + 1 by omega, pow_succ]
      simp only [hj, Bool.false_eq_true, ↓reduceIte] at prev
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using prev

private theorem shorter {B a b v t : ℕ} (ht : t ≤ B)
    (h : B*a ≤ B*b + v) : t*a ≤ t*b + v := by
  rcases Nat.le_total a b with hab | hba
  · exact (Nat.mul_le_mul_left t hab).trans (Nat.le_add_right _ _)
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hz := Nat.mul_le_mul_left z hba
  rw [Nat.add_mul, Nat.add_mul] at h
  omega

/-- An exact perturbation estimate for integer cells. The period v is close
to the ideal period 2*h*s in the sense B*|2*h*s-v| ≤ v. The origin a is
arbitrary, and the same phase works in all B cells of the parent. -/
theorem perturbed_half {a B h s v r n : ℕ} (hh : 0 < h) (hv : 0 < v)
    (hr : r < B) (hn : a + r*s ≤ n) (hn' : n < a + (r+1)*s)
    (hl : B*v ≤ B*(h*2*s) + v) (hu : B*(h*2*s) ≤ B*v + v)
    (ht : 2*(n % v) < v) :
    (r + (h*2*a/v + (if v ≤ h*2*s then 2 else 1))) % (h*2) < h + 2*1 := by
  let D := h*2
  let g := D*a/v
  let y := r + (g + (if v ≤ D*s then 2 else 1))
  have hD : 0 < D := Nat.mul_pos hh (by decide)
  have hlo : r*v ≤ r*(D*s) + v := shorter (Nat.le_of_lt hr) hl
  have hup : (r+1)*(D*s) ≤ (r+1)*v + v := shorter hr hu
  have ha : g*v ≤ D*a := Nat.div_mul_le_self (D*a) v
  have ha' : D*a < v*(g+1) := Nat.lt_mul_div_succ _ hv
  have nlo : D*a + r*(D*s) ≤ D*n := by
    rw [← Nat.mul_left_comm D r s, ← Nat.mul_add]
    exact Nat.mul_le_mul_left D hn
  have nup : D*n < D*a + (r+1)*(D*s) := by
    rw [← Nat.mul_left_comm D (r+1) s, ← Nat.mul_add]
    exact Nat.mul_lt_mul_of_pos_left hn' hD
  rw [Nat.mul_comm v, Nat.add_mul, Nat.one_mul] at ha'
  rw [Nat.add_mul r 1 v, Nat.one_mul] at hup
  -- The sign of the period error is common to the entire parent.
  have hvy : D*n < y*v + v := by
    unfold y
    rw [Nat.add_mul, Nat.add_mul]
    split
    · omega
    · next hv' =>
      have hw := Nat.mul_le_mul_left (r+1) (Nat.le_of_not_le hv')
      rw [Nat.add_mul r 1 v, Nat.one_mul] at hw
      omega
  have hy : y*v ≤ D*n + 2*v := by
    unfold y
    rw [Nat.add_mul, Nat.add_mul]
    split
    · next hv' =>
      have hw := Nat.mul_le_mul_left r hv'
      omega
    · omega
  have hd : D*(n%v) + (D*(n/v))*v = D*n := by
    rw [Nat.mul_assoc D (n/v) v, ← Nat.mul_add, Nat.mod_add_div']
  have hu' : D*(n%v) < h*v := by
    unfold D
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht hh
  have ylo : D*(n/v) ≤ y := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [Nat.succ_mul]
    omega
  have yup : y < D*(n/v) + (h + 2*1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [Nat.add_mul (D*(n/v)) _ v, Nat.add_mul h _ v]
    omega
  change y % D < _
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le ylo
  rw [hz, Nat.mul_add_mod]
  exact (Nat.mod_le z D).trans_lt (by omega)

/-- Integer formulation of the period approximation at all good levels.
B = 2^k, s = B^j, the ith ideal period is 2^(i+1)*s.
The actual periods may vary with j and i, and may be reused. -/
@[expose] def Periods (S : Finset ℕ) (k J : ℕ) (good : ℕ → Bool)
    (v : ℕ → ℕ → ℕ) : Prop :=
  ∀ j < J, good j = true → ∀ i < k,
    0 < v j i ∧
    2^k * v j i ≤ 2^k * (2^(i+1)*(2^k)^j) + v j i ∧
    2^k * (2^(i+1)*(2^k)^j) ≤ 2^k * v j i + v j i ∧
    ∀ x ∈ S, 2 * (x % v j i) < v j i

/-- Conversion from approximate periods to circular tests. Integer division
allows a single phase for all occupied cells of each parent. -/
theorem periods_to_blocks (S : Finset ℕ) (k J : ℕ) (good : ℕ → Bool)
    (v : ℕ → ℕ → ℕ) (h : Periods S k J good v) :
    Blocks S k 1 J good := by
  intro j hj gj u
  let B := 2^k
  let s := B^j
  let a := B*u*s
  have hb : 0 < B := Nat.two_pow_pos k
  have hs : 0 < s := Nat.pow_pos hb
  refine ⟨fun i => 2^(i+1)*a / v j i + (if v j i ≤ 2^(i+1)*s then 2 else 1), ?_⟩
  intro x hx hu i hi
  obtain ⟨hv, hl, hh, ht⟩ := h j hj gj i hi
  let r := x/s % B
  have hq : x/s/B = u := by
    rw [Nat.div_div_eq_div_mul]
    rw [pow_succ] at hu
    exact hu
  have he : x/s = B*u + r := by
    have H := Nat.mod_add_div (x/s) B
    rw [hq, Nat.add_comm] at H
    exact H.symm
  have hlo : a + r*s ≤ x := by
    have H := Nat.div_mul_le_self x s
    rw [he, Nat.add_mul] at H
    exact H
  have hup : x < a + (r+1)*s := by
    have H := Nat.lt_mul_div_succ x hs
    rw [he, Nat.add_assoc, Nat.mul_comm s, Nat.add_mul] at H
    exact H
  rw [pow_succ 2 i] at hl hh ⊢
  exact perturbed_half (Nat.two_pow_pos i) hv (Nat.mod_lt (x/s) hb) hlo hup hl hh (ht x hx)

/-- Final finite count with an explicit bound on the number of parents.
For 0 ≤ x < (2^k)^(J+1) one may take P = 2^k. -/
theorem period_bound (S : Finset ℕ) (k J P : ℕ) (good : ℕ → Bool)
    (v : ℕ → ℕ → ℕ) (h : Periods S k J good v)
    (hS : ∀ x ∈ S, x < P * (2^k)^J) :
    S.card ≤ P * ((1 + 2*k)^(goodCount good J) * (2^k)^(J - goodCount good J)) := by
  have hc : (parents S k J).card ≤ P := by
    rw [← card_range P]
    apply card_le_card
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul
      (Nat.pow_pos (Nat.two_pow_pos k))).mpr (hS y hy))
  exact (iterated_bound S k 1 J good (periods_to_blocks S k J good v h)).trans
    (Nat.mul_le_mul_right _ hc)

end HalfWindows
