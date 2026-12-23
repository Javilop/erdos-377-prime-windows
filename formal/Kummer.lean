module

public import Dyadic
public import Mathlib.Data.Nat.Choose.Factorization

/-! Application to common missing prime divisors of central binomial coefficients. -/

public section

namespace HalfWindows

open Finset

/-- Kummer's carry formula gives the required half-window at each prime power. -/
theorem no_carry {p x e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : ¬ p ∣ (2*x).choose x) : 2 * (x % p^e) < p^e := by
  rw [two_mul] at h
  have hc := Nat.factorization_eq_zero_of_not_dvd h
  let b := Nat.log p (x+x) + e + 1
  have hb : Nat.log p (x+x) < b := by unfold b; omega
  rw [Nat.factorization_choose' hp hb, card_eq_zero] at hc
  by_contra hn
  have hj : e ∈ Ico 1 b := mem_Ico.mpr ⟨he, by unfold b; omega⟩
  have hd : p^e ≤ x % p^e + x % p^e := by omega
  exact (notMem_empty e) (hc ▸ mem_filter.mpr ⟨hj, hd⟩)

/-- Each chosen power may come from any prime absent for every member of S.
No distinctness is needed. The two inequalities express the integer version
of an error of at most 1 / 2^k relative to the actual period. -/
theorem missing_prime_bound (S : Finset ℕ) (k J P : ℕ) (good : ℕ → Bool)
    (p e : ℕ → ℕ → ℕ)
    (h : ∀ j < J, good j = true → ∀ i < k,
      (p j i).Prime ∧ 0 < e j i ∧
      2^k * (p j i ^ e j i) ≤ 2^k * (2^(i+1)*(2^k)^j) + (p j i ^ e j i) ∧
      2^k * (2^(i+1)*(2^k)^j) ≤ 2^k * (p j i ^ e j i) + (p j i ^ e j i) ∧
      ∀ x ∈ S, ¬ p j i ∣ (2*x).choose x)
    (hS : ∀ x ∈ S, x < P * (2^k)^J) :
    S.card ≤ P * ((1 + 2*k)^(goodCount good J) * (2^k)^(J - goodCount good J)) := by
  refine period_bound S k J P good (fun j i => p j i ^ e j i) ?_ hS
  intro j hj gj i hi
  obtain ⟨hp, he, hl, hu, ht⟩ := h j hj gj i hi
  exact ⟨Nat.pow_pos hp.pos, hl, hu, fun x hx => no_carry hp he (ht x hx)⟩

end HalfWindows
