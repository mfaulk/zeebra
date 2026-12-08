# M41 R8, a coupled Poseidon2 AIR witness relation (#1746)

**Measured at:** `4f4e5618` for the Zeebra engine, with the three R8 shapes compiled
into a local release build of the matrix runner. macOS 15.7.3, rustc 1.95.0, development mode.

**Verdict:** reference.

R8 chains the full width-16 BabyBear Poseidon2 permutation from Plonky3
`0d803737b681774186cd283b1fd2d8e493655c82`. Each row has 298 trace cells and audits all 21
rounds. Sixteen transition constraints equate one permutation's output to the next input.
The public input of the first row is fixed to 0 through 15. This is a witness-consistency
task with a known input, so the full permutation is eligible under the plan's frontier
rule.

The AIR checker accepted the 1-, 2- and 4-permutation prefixes. It rejected a changed public
value at each height. Leaving public values free, a valid suffix with a different first
input still passed, but the all-zero assignment failed a permutation constraint. Repeating
the first valid permutation row twice violated all 16 transition equalities and no other
constraint. The two-row result depends on the shared boundary.

The single-permutation control had 314 variables, including 16 public values, and 314
generators. Zeebra and exact msolve 0.11.0 agreed on the 314-element reduced grevlex basis
digest, and msolve's leading ideal gave quotient dimension one. The two- and
four-permutation inputs are frozen for the campaign. Workstation scoring remains in
package A.

[Reproduction and records](../../research/1746-coupled-air/README.md)
