module ZeebraNemoExt

import Nemo
import Zeebra

# `lift` of an element of Nemo's generic finite field takes the target ring.
Zeebra.residue(c::Nemo.FqFieldElem) = BigInt(Nemo.lift(Nemo.ZZ, c))

end
