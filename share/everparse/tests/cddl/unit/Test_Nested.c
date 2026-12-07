/* Test the first-order iterators generated for nested arrays and tables,
   including two tables with the same key and value types but different
   `except` constraints. */

#include <stdio.h>
#include <assert.h>
#include "Nested.h"

#define PARSE(ty, bytes)                                                      \
  ({                                                                          \
    Pulse_Lib_Slice_slice__uint8_t s = { .elt = bytes, .len = sizeof bytes }; \
    FStar_Pervasives_Native_option__FStar_Pervasives_Native_tuple2__Nested_##ty##_Pulse_Lib_Slice_slice__uint8_t r = \
      Nested_validate_and_parse_##ty(s);                                      \
    assert(r.tag == FStar_Pervasives_Native_Some);                            \
    assert(r.v._2.len == 0);                                                  \
    r.v._1;                                                                   \
  })

static void test_nested_arrays(void)
{
  /* [[1, 2], [3]] */
  uint8_t bytes[] = { 0x82, 0x82, 0x01, 0x02, 0x81, 0x03 };
  Nested_nested_arrays a = PARSE(nested_arrays, bytes);
  assert(a.tag == Nested_Mknested_arrays1);
  cbor_det_array_iterator_t outer = a.case_Mknested_arrays1;
  uint64_t sum = 0;
  size_t count = 0;
  while (!Nested_is_empty_iterate_array_aux_env7_type_1(outer)) {
    Nested_aux_env7_type_1 inner = Nested_next_iterate_array_aux_env7_type_1(&outer);
    assert(inner.tag == Nested_Mkaux_env7_type_11);
    cbor_det_array_iterator_t it = inner.case_Mkaux_env7_type_11;
    while (!Nested_is_empty_iterate_array_aux_env7_type_2(it))
      sum += Nested_next_iterate_array_aux_env7_type_2(&it);
    count++;
  }
  assert(count == 2);
  assert(sum == 6);
}

static void test_nested_maps(void)
{
  /* {"a": [{1: h'aa'}, {}]} */
  uint8_t bytes[] = { 0xa1, 0x61, 0x61, 0x82, 0xa1, 0x01, 0x41, 0xaa, 0xa0 };
  Nested_nested_maps m = PARSE(nested_maps, bytes);
  assert(m.tag == Nested_Mknested_maps1);
  cbor_det_map_iterator_t it = m.case_Mknested_maps1;
  size_t entries = 0, tables = 0, inner_entries = 0;
  while (!Nested_is_empty_iterate_map_tstr_and_aux_env6_type_1(it)) {
    FStar_Pervasives_Native_tuple2__Pulse_Lib_Slice_slice__uint8_t_Nested_aux_env6_type_1 kv =
      Nested_next_iterate_map_tstr_and_aux_env6_type_1(&it);
    assert(kv._1.len == 1 && kv._1.elt[0] == 'a');
    assert(kv._2.tag == Nested_Mkaux_env6_type_11);
    cbor_det_array_iterator_t ait = kv._2.case_Mkaux_env6_type_11;
    while (!Nested_is_empty_iterate_array_aux_env6_type_2(ait)) {
      Nested_aux_env6_type_2 t = Nested_next_iterate_array_aux_env6_type_2(&ait);
      assert(t.tag == Nested_Mkaux_env6_type_21);
      cbor_det_map_iterator_t mit = t.case_Mkaux_env6_type_21;
      while (!Nested_is_empty_iterate_map_evercddl_uint_and_bstr(mit)) {
        FStar_Pervasives_Native_tuple2__uint64_t_Pulse_Lib_Slice_slice__uint8_t e =
          Nested_next_iterate_map_evercddl_uint_and_bstr(&mit);
        assert(e._1 == 1 && e._2.len == 1 && e._2.elt[0] == 0xaa);
        inner_entries++;
      }
      tables++;
    }
    entries++;
  }
  assert(entries == 1);
  assert(tables == 2);
  assert(inner_entries == 1);
}

static void test_two_tables(void)
{
  /* [{1: h'01'}, {0: h'00', 2: h'02'}] */
  uint8_t bytes[] = { 0x82, 0xa1, 0x01, 0x41, 0x01, 0xa2, 0x00, 0x41, 0x00, 0x02, 0x41, 0x02 };
  Nested_two_tables t = PARSE(two_tables, bytes);
  assert(t.intkey0.len == 1 && t.intkey0.elt[0] == 0x00);

  assert(t._x0.tag == FStar_Pervasives_Inr);
  cbor_det_map_iterator_t it0 = t._x0.case_Inr;
  size_t n0 = 0;
  while (!Nested_is_empty_iterate_map_evercddl_uint_and_bstr(it0)) {
    FStar_Pervasives_Native_tuple2__uint64_t_Pulse_Lib_Slice_slice__uint8_t e =
      Nested_next_iterate_map_evercddl_uint_and_bstr(&it0);
    assert(e._1 == 1 && e._2.elt[0] == 0x01);
    n0++;
  }
  assert(n0 == 1);

  /* The second table must skip key 0, which is excluded by its `except`
     constraint. */
  assert(t._x1.tag == FStar_Pervasives_Inr);
  cbor_det_map_iterator_t it1 = t._x1.case_Inr;
  size_t n1 = 0;
  while (!Nested_is_empty_iterate_map_evercddl_uint_and_bstr_except_aux_env5_map_constraint_2(it1)) {
    FStar_Pervasives_Native_tuple2__uint64_t_Pulse_Lib_Slice_slice__uint8_t e =
      Nested_next_iterate_map_evercddl_uint_and_bstr_except_aux_env5_map_constraint_2(&it1);
    assert(e._1 == 2 && e._2.elt[0] == 0x02);
    n1++;
  }
  assert(n1 == 1);
}

int main(void)
{
  test_nested_arrays();
  test_nested_maps();
  test_two_tables();
  printf("Nested: all tests passed\n");
  return 0;
}
