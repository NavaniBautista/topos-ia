# Apéndices A–E (BB, pp. 120–139)

[← Capítulos 4 y 5](cap4.md) · [Índice](README.md)

Los apéndices de BB dan el fondo de varios capítulos: qué clase de topos es el de una red (A y B), los grupoides de
§2 (C), una función de información en el caso no booleano (D) y una versión lineal de la información semántica (E).
Casi todos sus enunciados son precisos, y casi todos están demostrados. Hay tres erratas: la Prop C.2, la Prop D.1 y
la definición de negación de la p. 135.

## A. Topos locálicos e identidades difusas (pp. 120–125)

Dos pronósticos del clima pueden coincidir en el norte del país y diferir en el sur: son iguales «en el norte». Una
identidad difusa mide eso. No dice si dos cosas son iguales, sino dónde lo son.

**Qué dicen BB.** Un **Ω-conjunto** es un conjunto con una identidad difusa `δ(x, y)` que no vale «sí» o «no» sino un
abierto de Ω, el lugar donde `x` y `y` coinciden. Las fórmulas (18)–(24) (p. 120) dan sus axiomas, sus morfismos y su
composición. Según Bell, un topos locálico, como el de una red, es equivalente a la categoría de los Ω-conjuntos (p.
121). La Prop A.1 (p. 122) dice que un morfismo de Ω-conjuntos da una transformación natural entre las pregavillas
asociadas (26). La Prop A.2 (p. 123) dice que así se obtiene una equivalencia entre los Ω-conjuntos y las gavillas
sobre Ω. Es el teorema de Fourman y Scott (1979).

**En Lean** (`BB/OmegaSet.lean`, `BB/FourmanScott.lean`), para cualquier marco Ω (un álgebra de Heyting completa):

* los Ω-conjuntos forman una categoría: la composición (23) está bien definida, es asociativa (`OmegaSet.Hom.assoc`)
  y tiene identidades, por la distributividad del marco;
* la Prop A.1 (`propA1`);
* las secciones de la pregavilla asociada son las cubiertas abiertas de (28) (`secEquiv`), y la pregavilla es una
  gavilla (`presheaf_isSheaf`);
* el camino de regreso: el Ω-conjunto de las secciones locales de una gavilla, cuyo funtor asociado es la gavilla
  original;
* la Prop A.2: el funtor es fiel, pleno y esencialmente sobreyectivo (`Fs_faithful`, `Fs_full`, `Fs_essSurj`), así que
  es una equivalencia:

  ```lean
  theorem propA2 : (Fs (Ω := Ω)).IsEquivalence
  ```

**Demostrado.**

## B. El espacio de una red es un espectro (pp. 125–126)

El apéndice B traduce el orden de una red al lenguaje de la geometría algebraica. Los puntos de un anillo conmutativo
son sus ideales primos, y un primo está debajo de otro cuando está contenido en él: los primos minimales son los puntos
genéricos y los maximales, los cerrados.

**Qué dicen BB.** Un orden finito con la topología de Alexandrov es sobrio y es un espacio espectral: por Hochster
(1969), el espectro primo de un anillo conmutativo (p. 125). Un árbol, en la dirección del Thm 1.2, corresponde a un
anillo con un único ideal maximal, un anillo local (p. 125). La Prop B.1 (p. 126) lo dice para las redes: «el espacio
topológico canónico (es decir, sobrio) de una red es el espectro de Zariski de un anillo conmutativo, que es el
producto fibrado de un número finito de anillos locales sobre un producto de campos». El anillo se construye por
recurrencia sobre el número de primos con dos operaciones, pegar un orden a lo largo de un abierto de otro y juntar
varios puntos maximales; BB atribuyen el método a Lewis (1973). Siguen tres ejemplos (p. 126):

* I: el orden de dos puntos `β < α`, el de los Shadoks, es el espectro de cualquier anillo de valuación discreta, como
  las series formales `K[[x]]`;
* II: una cadena de tres puntos, pegando `K[[x]]` y `K((x))[[y]]` sobre `K((x))` (38);
* III: las cadenas de cualquier longitud (40)–(41), que son las redes más simples.

**En Lean**, de los ejemplos al caso general:

* **el ejemplo I** (`BB/Spectrum.lean`): para todo anillo de valuación discreta, el espectro tiene exactamente dos
  puntos, el genérico debajo del cerrado (`shadoks`; para `K[[x]]`, `shadoks_powerSeries`). Las uniones disjuntas de
  órdenes corresponden a productos de anillos (`specProd`, `Realizable.sum`);
* **las dos operaciones** (`BB/Lewis.lean`). La primera es pegar a lo largo de un abierto: el punto genérico de un
  anillo toma el lugar del punto cerrado del otro (`dm`, la construcción de (38)). La segunda es juntar puntos
  maximales (`wedge`). Con ellas salen **los ejemplos II y III**, las cadenas de cualquier longitud (`chain`), y la
  «confluencia» `{β₁, β₂ < α}` del Lema 2.6, un punto cerrado sobre dos genéricos (`confluence`). En una red, `α` es
  una capa que alimenta a dos capas de salida;
* **los árboles** (`BB/LewisTree.lean`): todo árbol finito con raíz, con la raíz arriba, es el espectro de un anillo
  local, como dicen BB en la p. 125 (`tree_localOver`), y todo bosque es un espectro (`realizable_forest`). La torre
  de campos `ℚ ⊂ ℚ((x₁)) ⊂ ℚ((x₁))((x₂)) ⊂ ⋯` del ejemplo III aparece sola en la inducción;
* **el pegado general** (`BB/Glue.lean`): un producto fibrado sobre un producto de campos `kʳ` pega dos espectros a lo
  largo de `r` puntos a la vez (`glue`; `dm` y `wedge` son casos con `r = 1`). Así una capa puede quedar debajo de dos
  puntos maximales, como en un bloque residual;
* **redes reales** (`BB/LewisDNN.lean`): los órdenes de un bloque residual (las ResNet) y de un módulo *inception*
  (GoogLeNet: Szegedy y otros, 2015) son espectros primos (`realizable_resblock`, `realizable_inception`);
* **todo orden finito** (`BB/LewisFinite.lean`), en particular el de cualquier red. Se quita un punto minimal, el
  resto es un espectro por inducción, y el punto se vuelve a pegar con un abanico, un anillo con un punto genérico
  debajo de `r` puntos cerrados (`realizable_finite`). En la forma topológica de la Prop B.1:

  ```lean
  theorem prop_B_1_top (X : Type) [PartialOrder X] [Finite X] :
      ∃ (R : Type) (_ : CommRing R), Nonempty (PrimeSpectrum R ≃ₜ WithLowerSet X)
  ```

**Demostrado**: el espacio de toda red, y de todo orden finito, es el espectro primo de un anillo conmutativo. Falta
la forma exacta que da BB, un solo producto fibrado de anillos locales sobre un producto de campos: aquí el anillo se
construye por pasos, y cada paso es un producto fibrado sobre un producto de campos.

## C. Objetos clasificadores de grupoides (pp. 126–128)

**Qué dicen BB.** La Prop C.1 (p. 126): un grupoide conexo es equivalente a su grupo fundamental, el grupo de
automorfismos de cualquiera de sus objetos. La equivalencia depende de elegir caminos, y esa elección no es natural (p.
127). La Prop C.2 (p. 128): fijado un objeto `X`, el topos del grupoide es isomorfo al de las gavillas sobre el álgebra
de Boole de las órbitas de `X`, con su topología canónica (una familia cubre a `p` si su unión es `p`).

**En Lean** (`BB/Induction.lean`). La Prop C.1 es `propC1`. **Demostrada.**

**Errata en la Prop C.2**, leyendo el topos como el de los conjuntos con una acción del grupoide. Si el grupo `ℤ/2`
actúa sobre un punto, hay una sola órbita, el álgebra de Boole tiene un solo átomo y sus gavillas son los conjuntos.
Pero los conjuntos con una acción de `ℤ/2` no forman una categoría equivalente a la de los conjuntos:

```lean
theorem propC2_false : IsEmpty (Action (Type) G2 ≌ Type)
```

Lo que sí es cierto es la parte lógica: los subobjetos de `X` forman un álgebra de Boole cuyos átomos son las órbitas
(`isAtom_iff`, capítulo 2). El topos sabe más que los subobjetos de un solo objeto.

## D. Funciones de información no booleanas (pp. 128–130)

**Qué dicen BB.** El sitio es la cadena `Sₙ = 0 → 1 → ⋯ → n`, la red más simple. Se fija una pregavilla finita `E`
sobre ella cuyos mapas `Eₖ → Eₖ₋₁` son inyectivos, y una proposición es un subobjeto de `E`: una cadena decreciente
`Tₙ ⊆ ⋯ ⊆ T₀` con cada `Tₖ` dentro de `Eₖ` (p. 128). Luego:

* el Lema D.1 (p. 128): la implicación `Q ⇒ T` se calcula capa por capa, `U₀ = T₀ ∪ (E₀ \ Q₀)` y
  `Uₖ = Uₖ₋₁ ∩ (Tₖ ∪ (Eₖ \ Qₖ))`;
* el Lema D.2 (p. 129): la función ψ_δ(T) = Σₖ δₖ μ(Tₖ), con pesos δ₀ > δ₁ > ⋯ > δₙ > 0 y una medida μ > 0, es
  estrictamente creciente;
* la Def. D.3 (p. 129): una función φ es cóncava si para todo `T ≤ T′` y toda proposición `Q` la expresión (45),
  `φ(Q ⇒ T) − φ(T) − φ(Q ⇒ T′) + φ(T′)`, es positiva («positiva» en el sentido francés, `≥ 0`), y estrictamente
  cóncava si es estrictamente positiva;
* la Prop D.1 (p. 129): si cada δₖ es mayor que la suma de los siguientes, ψ_δ es cóncava.

En la p. 130 advierten que ψ_δ no es estrictamente cóncava, proponen su logaritmo y terminan con una expectativa: «es
natural esperar» que una función así exista en el sitio de toda red.

**En Lean** (`BB/Chains.lean`):

* el Lema D.1, en forma cerrada: `(Q ⇒ T)ₖ` es la intersección de los `Tⱼ ∪ (Eⱼ \ Qⱼ)` con `j ≤ k`, y cumple la
  propiedad que define la implicación;

  ```lean
  theorem lemma_D1 {E Q T V : Fin (n + 1) → Finset α} (hV : IsSub E V) :
      (∀ k, V k ∩ Q k ⊆ T k) ↔ ∀ k, V k ⊆ imp E Q T k
  ```

* el Lema D.2 (`lemma_D2`). **Demostrados.**

**Errata en la Prop D.1.** Ya con dos capas, ψ_δ no es cóncava para ningún δ admisible. Basta un punto `x`, con
`E = ({x}, {x})`, `μ = 1`, `T = (∅, ∅)` y `T′ = Q = ({x}, ∅)`: entonces `Q ⇒ T = ⊥` y `Q ⇒ T′ = ⊤`, y la expresión
(45) vale `−δ₁ < 0`.

```lean
theorem propD1_false (δ : Fin 2 → ℝ) (hδ : 0 < δ 1) :
    ¬ ∀ (E Q T T' : Fin 2 → Finset Unit), IsSub E Q → IsSub E T → IsSub E T' →
      (∀ k, T k ⊆ T' k) → 0 ≤ ψ δ 1 (imp E Q T) - ψ δ 1 T - ψ δ 1 (imp E Q T') + ψ δ 1 T'
```

La prueba de BB (p. 129) agranda `T₀` a `T′₀` y compara capa por capa. La capa 0 suma los puntos de `T′₀ \ T₀` que
están fuera de `Q₀`. Cada capa `k ≥ 1` debería restar los que están **dentro** de `Q₀` (y en `V₁ ∩ ⋯ ∩ Vₖ`, con
`Vⱼ = Tⱼ ∪ (Eⱼ \ Qⱼ)`), pero BB escriben los de fuera, y así el peso δ₀ parece compensarlos. En el ejemplo, `x` está
dentro de `Q₀`: la capa 0 aporta 0 y la capa 1, `−δ₁`.

**La concavidad estricta.** Leída al pie de la letra, ninguna función es estrictamente cóncava: con `T = T′`, o con
`Q = ⊤`, la expresión (45) vale 0. En el caso booleano (`n = 0`) tampoco con la lectura más generosa (`T < T′` y
`Q ≠ ⊤`), en cuanto hay dos puntos, así que el logaritmo no lo arregla (`CBH.not_strictConcave`, capítulo 3). La
expectativa de la p. 130 no está formalizada ni refutada.

## E. Información semántica lineal (pp. 130–139)

La lógica lineal de Girard (1987) es una lógica de recursos: `A ⊸ B` se lee «gastando `A` se obtiene `B`», como diez
pesos que se cambian por un café. Después del cambio, los diez pesos ya no están.

**Qué dicen BB.** Para acercarse a las lenguas naturales, en la línea de Lambek y Montague, BB proponen una
información semántica lineal: las proposiciones viven en una categoría monoidal simétrica cerrada, y la negación de
`A` es `A ⊸ P` para un objeto fijo `P`. Los enunciados:

* **Prop E.3** (p. 138): para cada objeto `P`, `A ↦ (A ⊸ P)` es una *negación tensorial* con polo `P`. Sus dos
  axiomas son las biyecciones (63) y (64);
* **Lema E.1** (p. 137): la doble negación es una mónada fuerte, con transformaciones `¬¬A ⊗ B → ¬¬(A ⊗ B)` (54) y
  `A ⊗ ¬¬B → ¬¬(A ⊗ B)` (55);
* **Prop E.1** (p. 135): el exponencial `!` permite localizar el producto en una proposición;
* **Prop E.2** (p. 138): `¬` es monoidal si y sólo si, para cada objeto `A`, la unidad `η` en `¬A` es un isomorfismo
  `¬A → ¬¬¬A`. BB la atribuyen a Hasegawa, citando a Melliès y Tabareau. *Conmutativo*, en BB, es el caso en que `¬`
  es monoidal: la mónada `¬¬` es conmutativa en el sentido de Kock. Su **corolario**, en ese caso: `¬` da una
  equivalencia entre los objetos donde `η` es un isomorfismo y su categoría opuesta (BB citan [Bel08, Prop. 1.31]);
* **Lema E.2** (p. 139): si hay una flecha `P → P ⊗ Q`, condicionar por `Q` manda una teoría que excluye `P` a otra
  que también lo excluye.

**En Lean** (`BB/Linear.lean`), en cualquier categoría monoidal simétrica cerrada, salvo donde se dice:

* la Prop E.3: el funtor contravariante, las biyecciones (63) `Hom(B, ¬A) ≃ Hom(A, ¬B)` y
  (64) `Hom(A ⊗ B, ¬C) ≃ Hom(A, ¬(B ⊗ C))`, y el polo `¬1 ≅ P` (`negFunctor`, `basic`, `tensorial`, `pole`). La
  biyección (63) es una adjunción (`negAdj`);
* el Lema E.1, construido como en la prueba de BB: (64), luego (63), luego `¬`, luego (64) otra vez, a partir de la
  unidad `η` de (65) (`strength`, `costrength`);
* la Prop E.1: las proposiciones implicadas por `!Γ` (un comonoide) contienen a `1` y son cerradas bajo `⊗`, y actúan
  por condicionamiento sobre las teorías que excluyen `!Γ` (`exclusionAction`);

  ```lean
  theorem prop_E_1 : Nonempty (G ⟶ 𝟙_ C) ∧
      ∀ {Q Q' : C}, Nonempty (G ⟶ Q) → Nonempty (G ⟶ Q') → Nonempty (G ⟶ Q ⊗ Q')
  ```

* el Lema E.2 (`lemma_E_2`);
* la Prop E.2 **en el modelo de los conjuntos**, con `⊗ = ×` y `¬A = A → P` (`SetModel.prop_E_2`). Ahí las dos
  condiciones valen exactamente cuando `P` tiene a lo más un elemento (`negMonoidal_iff`). BB notan (p. 139) que ya
  para `A = 1` la condición, `P ≈ ((P ⇒ P) ⇒ P)`, no es trivial; con `P = 2` falla (`prop_E_2_set`). El teorema en
  una categoría cualquiera no está formalizado;
* el corolario, en cualquier categoría monoidal simétrica cerrada y sin suponer que `¬` sea monoidal
  (`cor_prop_E_2`).

**Errata en la p. 135.** BB definen una negación como un funtor `¬ : A → Aᵒᵖ` cuyo opuesto es adjunto **izquierdo**
de `¬`, y deducen «una biyección canónica entre `Hom(¬A, B)` y `Hom(¬B, A)`». La negación de la Prop E.3 no cumple
esa definición, ya en los conjuntos: con `P = 2`, `A = ∅` y `B = 1`, `Hom(¬A, B) = Hom(1, 1)` tiene un elemento y
`Hom(¬B, A) = Hom(2, ∅)` está vacío.

```lean
theorem erratum_E : ¬ ∀ (A B : Type), Nonempty (((A → Bool) → B) ≃ ((B → Bool) → A))
```

La adjunción que BB escriben, `¬ᵒᵖ ⊣ ¬`, no existe (`erratum_E_adj`). La que existe es `¬ ⊣ ¬ᵒᵖ` (`negAdj`), y da la
biyección correcta, la (63) de la p. 138: `Hom(B, ¬A) ≃ Hom(A, ¬B)`.

## Resumen

| BB | Qué dice | En Lean | Estado |
|---|---|---|---|
| Prop A.1, p. 122 | morfismos dan transformaciones naturales | `propA1` | demostrado |
| Prop A.2, p. 123 | Ω-conjuntos = gavillas sobre Ω | `propA2`, `presheaf_isSheaf` | demostrado |
| p. 125 | un árbol es el espectro de un anillo local | `tree_localOver` | demostrado |
| ejemplos I–III, p. 126 | Shadoks; cadenas | `shadoks`, `chain` | demostrado |
| Prop B.1, p. 126 | el espacio de una red es un espectro | `realizable_finite`, `prop_B_1_top` | demostrado; la forma del anillo, por pasos |
| Prop C.1, p. 126 | grupoide conexo ≃ grupo | `propC1` | demostrado |
| Prop C.2, p. 128 | el topos de un grupoide son gavillas sobre las órbitas | `propC2_false` | errata |
| Lemas D.1–D.2, pp. 128–129 | implicación en cadenas; ψ_δ creciente | `lemma_D1`, `lemma_D2` | demostrado |
| Prop D.1, p. 129 | ψ_δ es cóncava | `propD1_false` | errata |
| p. 130 | una función así existe para toda red | — | abierto |
| Prop E.3, p. 138 | negación tensorial | `negAdj`, `tensorial`, `pole` | demostrado |
| Lema E.1, p. 137 | la doble negación es fuerte | `strength`, `costrength` | demostrado |
| Prop E.1, p. 135 | localizar con `!` | `prop_E_1`, `exclusionAction` | demostrado |
| Prop E.2, p. 138 | `¬` monoidal ⟺ `η` iso en los `¬A` | `SetModel.prop_E_2`, `prop_E_2_set` | en los conjuntos |
| corolario, p. 138 | `¬` da una equivalencia con la opuesta | `cor_prop_E_2` | demostrado, sin suponer `¬` monoidal |
| Lema E.2, p. 139 | condicionar preserva la exclusión | `lemma_E_2` | demostrado |
| p. 135 | `Hom(¬A, B) ≃ Hom(¬B, A)`; `¬ᵒᵖ ⊣ ¬` | `erratum_E`, `erratum_E_adj` | errata |

[← Capítulos 4 y 5](cap4.md) · [Índice](README.md)
