# Capítulo 1. Arquitecturas (BB, pp. 8–19)

[Índice](README.md) · [Capítulo 2 →](cap2.md)

El capítulo 1 convierte una red neuronal en un topos. El camino tiene cuatro pasos: la red es un grafo; las
actividades de sus capas forman una pregavilla sobre ese grafo; en cada capa donde se juntan varias entradas hay que
hacer una pequeña cirugía; y el resultado es el topos de las gavillas sobre un conjunto ordenado. Al final, BB
describen la forma de ese orden (Thm 1.2).

Casi todo el capítulo está demostrado en el núcleo, `ToposIA/`. La formalización encontró cinco frases que, tal
como están escritas, son falsas. Las cinco fallan por la misma causa, que en el bloque residual dos puntas son
comparables, pero no se arreglan igual. La Prop 1.1 (i) se vuelve cierta leyendo el sitio como un orden y no como
una categoría libre, que es lo que hace la biblioteca. En ese orden fallan las dos descripciones de §1.3, y la
biblioteca pone otros valores en la tang y en la estrella. Las dos frases del Thm 1.2 se resuelven con la explicación
que dan los propios BB en la p. 19.

**El ejemplo de todo el capítulo** es el bloque residual de ResNet (He, Zhang, Ren y Sun, 2016), la pieza con la que
se construyen las redes de visión más usadas. En la biblioteca se llama `res`: cuatro capas `0 → 1 → 2 → 3` y un atajo
`1 → 3`. La capa 3 recibe de dos capas, la 1 y la 2, y suma lo que le llega.

## 1.1 El grafo (p. 8)

**Qué dicen BB.** «Las capas y las conexiones directas entre capas de una red neuronal artificial forman un grafo
orientado finito Γ, que es dirigido y clásico». *Dirigido* quiere decir que «hay un camino de `a` a `b`» es un orden
parcial: no hay ciclos orientados. *Clásico* quiere decir que entre dos vértices hay a lo más una arista y que
ningún vértice tiene un lazo. Las redes recurrentes, que sí tienen ciclos, se despliegan en el tiempo, y el ciclo
desaparece (su figura 1.1).

**En Lean.** Una red es un grafo finito sin ciclos orientados; `ofEdges` construye una a partir de su lista de
aristas. Después de la cirugía de §1.3 el grafo sigue sin ciclos:

```lean
theorem acyclic {u v : Fork G} (h₁ : Fork.Reach u v) (h₂ : Fork.Reach v u) : u = v
```

**Demostrado.**

## 1.2 Las actividades forman una pregavilla (pp. 9–10)

**Qué dicen BB.** En una cadena de capas, el funcionamiento de una red ya entrenada es un funtor: a cada capa le
toca el conjunto `Xₖ` de las actividades posibles de sus neuronas, y a cada arista, el mapa que calculan los
pesos aprendidos. Los pesos también forman un funtor, `W`: en la capa `k`, el producto de los pesos de esa capa en
adelante. BB adelantan aquí la idea del Thm 1.1: la retropropagación es un flujo de transformaciones naturales de `W`.

**En Lean.** Para una red cualquiera, no sólo una cadena, la pregavilla de actividades es `Xw`. Su valor en un punto
`y` no es la actividad de una capa sino un **paso local**: las actividades de todas las capas debajo de `y` que
cumplen la ecuación de cada capa cuyas entradas están todas debajo de `y` (`Loc`). Así la funtorialidad es
inmediata, y se evita el problema de §1.3.

El hecho que hace de `Xw` un buen modelo del funcionamiento: para cada entrada hay exactamente una sección global,
el paso hacia adelante.

```lean
theorem section_input_unique (ε : ∀ b, Input b → E b) : ∃! s : (Xw f w).sections, inputs s = ε
```

Las secciones globales son justamente las familias que cumplen todas las ecuaciones de las capas
(`sectionsEquiv`), y el paso hacia adelante que deriva el Lema 1.1 es una de ellas (`fwd_section`).

**Demostrado**, con la corrección de §1.3 en la definición de `Xw`.

## 1.3 La cirugía en las fusiones (pp. 10–12)

**Qué dicen BB.** El problema está en las capas que reciben de varias. Un funtor sobre la categoría libre del grafo
no sabe que la capa 3 del bloque residual necesita *a la vez* lo que viene de 1 y de 2. BB lo arreglan con una
cirugía: entre la capa `a` y las capas `a′, a″, …` que le mandan información insertan dos objetos nuevos, una
**estrella** `A★` y una **tang** `A`, con flechas `a′ → A★`, `a″ → A★`, `A★ → A` y `a → A`. Es un tenedor: las
capas `a′, a″, …` son las **puntas**, `A★ → A` es la **tang** y `a → A` es el **mango** (p. 10). La topología de
Grothendieck sólo tiene una cubierta no trivial: en cada estrella, la que forman las flechas de las puntas (pp. 11–12).

**En Lean.** El grafo con tenedores es `Fork.Adj`, y su alcanzabilidad, `Fork.Reach`. La topología es `J`. No está en
BB, pero la biblioteca demuestra que `J` es la topología generada por los tenedores (`J_eq_gen`), lo que da una fórmula
cerrada para sus cubiertas, la de Caramello y Lafforgue (`mem_J_iff`).

**Dos erratas.** BB describen también qué pasa en los puntos nuevos, y las dos descripciones fallan cuando las puntas
son comparables, como en el bloque residual: la capa 2 está debajo de la 1.

* **El producto en la tang** (p. 11): «sobre un punto como `A★` y `A` ponemos el producto de todos los conjuntos que
  llegan», con las proyecciones como restricciones. En el bloque residual hay dos maneras de bajar de la tang `A₃` a
  la capa 2: directamente, y pasando por la capa 1. Una pregavilla tiene que dar lo mismo por los dos caminos, y eso
  obliga a que la segunda coordenada del producto sea función de la primera, en *todo* el producto. Con dos neuronas
  booleanas es falso (`product_not_functorial`, `product_not_functorial_bool`). La biblioteca pone en la tang los
  pasos locales; en la tang no son el producto, ni siquiera el límite de las puntas (`Loc.ext_tang`,
  `TipNet.tang_not_limit`).
* **La gavillificación** (p. 12): «la gavilla `C★` asociada a una pregavilla constante `C` reemplaza `C` en `A★` por
  un producto `Cⁿ`». El mismo argumento, en la estrella: si un valor en `A★` es el producto de los valores de las
  puntas, con las proyecciones como restricciones, la segunda punta sólo puede tener un elemento
  (`product_forces_subsingleton`, `res_product_false`). Con `C` el conjunto de dos elementos, no hay tal gavilla
  (`res_sheafification_false`). El valor correcto en la estrella es el de las familias compatibles de las puntas,
  que respeta que la capa 2 esté debajo de la 1.

## 1.4 La retropropagación (pp. 12–15)

**Qué dicen BB.** Para entrenar una red se calcula cómo cambia la salida cuando se mueve un peso. El Lema 1.1 da la
fórmula: la derivada de la salida respecto de los pesos de la capa `a` es una **suma sobre los caminos** de `a` a la
salida, y cada camino aporta el **producto de las jacobianas** de las capas que recorre (1.10). Componiendo con la
derivada de la función de costo `F` sale el gradiente (1.3).

**En Lean.** El modelo es explícito: espacios normados de dimensión finita en lugar de variedades, y los datos de
entrada fijos. `fwd` es el paso hacia adelante; `Pth a n`, los caminos de `a` a `n`, que son finitos; `jac γ`, el
producto de las jacobianas a lo largo de `γ`; `Dw`, la derivada respecto del peso.

```lean
theorem lemma_1_1 (hf : ∀ b, Differentiable ℝ fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) =>
    f b p.1 p.2) (a n : G.V) :
    HasFDerivAt (fun v : W a => fwd f (Function.update w₀ a v) n)
      (∑ γ : G.Pth a n, (jac f w₀ γ).comp (Dw f w₀ a)) (w₀ a)
```

`backprop` es la misma fórmula compuesta con la derivada de `F`. **Demostrado, en un modelo explícito.**

**El Thm 1.1** (p. 14): «la retropropagación es un flujo de transformaciones naturales de `W`, calculado a partir de
colecciones de singuletes en `X`». No es un enunciado preciso: no dice qué endomorfismo de `W`, ni con qué datos. La
biblioteca `BB` demuestra una lectura (`BB/Flow.lean`). `W` es la pregavilla de los pesos: en `x`, los pesos de las
capas a las que `x` llega, con las proyecciones como restricciones. El «singulete» es una sección `ξ` de `X^w`, el
funcionamiento de la red, que se congela mientras se da el paso. Con eso:

* el paso de gradiente congelado en `ξ` es una **transformación natural** de `W` en sí misma: restringir y luego dar
  el paso es lo mismo que dar el paso y luego restringir;

  ```lean
  theorem thm_1_1 (ξ : ∀ b, E b) (n : G.V) (Fstar : E n →L[ℝ] ℝ) (S : ∀ b, (W b →L[ℝ] ℝ) → W b)
      (η : ℝ) (w₀ : ∀ b, W b) {x y : G.V} (hxy : y ∈ Down (G := G) x) (w : Wx (W := W) x) :
      resW hxy (step f ξ n Fstar S η w₀ x w) = step f ξ n Fstar S η w₀ y (resW hxy w)
  ```

* el jacobiano congelado a lo largo de un camino que sale de `a` sólo lee los pesos de las capas a las que `a`
  llega: la retropropagación es local (`jacξ_congr`);
* en el funcionamiento verdadero, el gradiente congelado es el del Lema 1.1 (`jacξ_eq`, `dF_eq`).

Como las composiciones de transformaciones naturales son naturales, una sucesión de pasos, cada uno con su propio
`ξ`, es un flujo de transformaciones naturales. **Demostrado en una lectura.** El congelamiento es esencial: si las
actividades se recalculan con todos los pesos, el paso en `x` depende de pesos de capas anteriores a `x`, y no hay
por qué esperar naturalidad. Esa observación no está demostrada.

## 1.5 El topos de una red (pp. 15–18)

**Qué dicen BB.** `X` es el conjunto de vértices del grafo con tenedores sin las estrellas, y `C_X`, la
subcategoría que generan. La Prop 1.1 (p. 16) dice: (i) `C_X` es un orden parcial; (ii) toda pregavilla sobre `C`
induce una sobre `C_X`; (iii) toda pregavilla sobre `C_X` viene de una única gavilla sobre `C`. De ahí el corolario:
**el topos de la red es el de las pregavillas sobre el orden `X`**. La Prop 1.2 y su corolario (p. 17) lo
identifican con las gavillas sobre `X` con la topología de Alexandrov: la de los conjuntos cerrados hacia abajo.

**En Lean.** Los puntos (ii) y (iii) son `restrict_isEquivalence`, un lema general, y su caso:

```lean
theorem prop_1_1_iii : (sheafToPresheaf (J G) (Type) ⋙ restrict G).IsEquivalence
```

`cor_1` es la equivalencia del corolario. `prop_1_2` y `cor_2` son la Prop 1.2 y su corolario. **Demostrado.**

**Una errata en (i).** Si `C` es la categoría libre del grafo con tenedores, como dice la p. 10, `C_X` no es un
orden: en el bloque residual hay dos caminos distintos entre la tang de la capa 3 y la capa 2, uno directo y otro por
la capa 1.

```lean
theorem not_thin : ¬ Subsingleton (Quiver.Path A₃.1 x₂.1)
```

La demostración de BB supone que dos caminos que se separan en una punta tienen que llegar a tangs distintas, y eso
falla aquí: los dos llegan a la misma. Si `C` es el orden («`x ≤ y` cuando hay un morfismo de `x` a `y`», p. 16), (i)
es cierto por definición. La biblioteca lee el sitio como ese orden, y así todo lo demás funciona.

**La advertencia de la p. 18.** BB observan que en el funcionamiento ordinario el valor en la tang es el producto de
las puntas, y concluyen: «el funcionamiento hacia adelante no refleja la complejidad del conjunto Ω», el álgebra de
Heyting de los abiertos de `X`; «la retropropagación también escapa a esa complejidad». Con datos, la lógica del topos
sí ve algo. El valor de verdad de «hay un estado mixto», es decir, un estado al que llegan muestras que cumplen `P` y
muestras que no, es exactamente el conjunto de los puntos que no deciden `P` (`exists_mixed_eq_undecided`). Y el
topos fuerza «no hay estados mixtos» en un punto si y sólo si todo punto minimal debajo de él decide `P`
(`forces_not_mixed_iff`): la negación intuicionista mira el fondo de la red. Es la sesión 6 del seminario
([GUIA.md](../GUIA.md), §6.2).

## 1.6 La forma del orden: el Thm 1.2 (pp. 18–19)

**Qué dicen BB.** «El orden `X` de una red está hecho de un número finito de árboles, con raíz en los puntos
maximales, que se juntan en los puntos minimales». Luego lo explican: los minimales son las salidas y las puntas; los
maximales, las entradas y las tangs; «las únicas divergencias posibles ocurren en las puntas»; y «las puntas y las
tangs están unidas por una flecha irreducible» (p. 19).

**Lo que es cierto.** La explicación de BB es la lectura correcta del teorema, y está demostrada. Recuerde que en `X`
**arriba sabe más**: las entradas están arriba y las salidas abajo.

```lean
theorem isMin_cases {x : X G} (hx : IsMin x) : ∃ a, x.1 = .orig a ∧ (Output a ∨ Tip a)

theorem isMax_cases {x : X G} (hx : IsMax x) : (∃ a, x.1 = .orig a ∧ Input a) ∨ ∃ a h, x.1 = .tang a h
```

Los recíprocos valen sólo en parte: toda salida es minimal y toda tang es maximal (`output_isMin`, `tang_isMax`), y
toda entrada que no es punta es maximal (`input_isMax`). Una entrada que es punta de una fusión queda debajo de su
tang, y una punta que alimenta también a otra capa no es minimal. En la red `xn` de la sesión 1, la entrada 0 es las
dos cosas (`XorNet.input_tip_not_extremal`). Las divergencias: si un punto tiene dos cubiertas distintas justo
arriba, es una punta.

```lean
theorem divergence {x y z : X G} (hy : x ⋖ y) (hz : x ⋖ z) : y = z ∨ ∃ a, x.1 = .orig a ∧ Tip a
```

**Dos erratas.** En el bloque residual:

* dos de los árboles comparten un punto que no es minimal. La entrada y la tang de la capa 3 son maximales, y las
  dos están arriba de la capa 1, que no es minimal;

  ```lean
  theorem not_joined_minimal : IsMax x₀ ∧ IsMax A₃ ∧ x₀ ≠ A₃ ∧ x₁ ≤ x₀ ∧ x₁ ≤ A₃ ∧ ¬ IsMin x₁
  ```

* la punta 2 no está unida a la tang de la capa 3 por una flecha irreducible: entre ellas está la capa 1.

  ```lean
  theorem not_irreducible : Tip (G := res) 2 ∧ ¬ x₂ ⋖ A₃
  ```

Las dos fallan por la misma razón que las erratas de §1.3: el atajo hace comparables a dos puntas.

## Resumen del capítulo

| BB | Qué dice | En Lean | Estado |
|---|---|---|---|
| p. 8 | la red es un grafo dirigido | `acyclic` | demostrado |
| pp. 9–10 | las actividades forman una pregavilla; cada entrada da un funcionamiento | `Xw`, `section_input_unique` | demostrado |
| p. 11 | en la tang, el producto de lo que llega | `product_not_functorial` | errata |
| p. 12 | la gavillificación pone un producto en la estrella | `res_sheafification_false` | errata |
| p. 12 | la topología de los tenedores | `J_eq_gen`, `mem_J_iff` | demostrado; no está en BB |
| Lema 1.1, p. 14 | la derivada es una suma sobre caminos | `lemma_1_1`, `backprop` | en un modelo explícito |
| Thm 1.1, p. 14 | la retropropagación es un flujo natural | `thm_1_1`, `jacξ_congr`, `dF_eq` | demostrado en una lectura |
| Prop 1.1 (i), p. 16 | `C_X` es un orden | `not_thin` | errata en la categoría libre; cierto en el orden |
| Prop 1.1 (ii)–(iii) y corolario, p. 16 | el topos es el de las pregavillas sobre `X` | `prop_1_1_iii`, `cor_1` | demostrado |
| Prop 1.2 y corolario, p. 17 | … y el de las gavillas de Alexandrov | `prop_1_2`, `cor_2` | demostrado |
| p. 18 | el funcionamiento no ve la lógica Ω | `exists_mixed_eq_undecided` | con datos, sí la ve |
| Thm 1.2, pp. 18–19 | minimales, maximales y divergencias | `isMin_cases`, `isMax_cases`, `divergence` | demostrado en la lectura de BB; lo recíproco, sólo en parte (`XorNet.input_tip_not_extremal`) |
| Thm 1.2, pp. 18–19 | los árboles se juntan en los minimales; puntas y tangs, por una flecha irreducible | `not_joined_minimal`, `not_irreducible` | erratas |

[Índice](README.md) · [Capítulo 2 →](cap2.md)
