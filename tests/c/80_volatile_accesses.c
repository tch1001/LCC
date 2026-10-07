/* Volatile scalar, array, pointer, and aggregate-member accesses. */
#include <stdio.h>

struct device_state {
  volatile unsigned status;
  volatile int samples[4];
  volatile unsigned counter;
};

static volatile unsigned trace[8];
static volatile struct device_state device;

static void fill_trace(volatile unsigned *output, unsigned seed)
  __attribute__((noinline));

static void fill_trace(volatile unsigned *output, unsigned seed)
{
  int index;
  for (index = 0; index < 8; ++index) {
    seed = seed * 5U + 3U;
    output[index] = seed;
  }
}

static unsigned read_trace(const volatile unsigned *input)
  __attribute__((noinline));

static unsigned read_trace(const volatile unsigned *input)
{
  unsigned checksum = 0;
  int index;
  for (index = 0; index < 8; ++index)
    checksum = checksum * 17U + input[index];
  return checksum;
}

int main(void)
{
  unsigned checksum;
  int sample_sum;

  fill_trace(trace, 1U);
  device.status = 1U;
  device.status |= 4U;
  device.samples[0] = 10;
  device.samples[1] = -20;
  device.samples[2] = 30;
  device.samples[3] = -40;
  device.counter = 0U;
  device.counter++;
  ++device.counter;

  checksum = read_trace(trace);
  sample_sum = device.samples[0] + device.samples[1]
             + device.samples[2] + device.samples[3];
  printf("volatile %u %u %u %d\n",
         trace[0], trace[7], checksum, sample_sum);
  printf("device %u %u\n", device.status, device.counter);
  return trace[0] == 8U && trace[7] == 683593U
      && checksum == 464249044U && sample_sum == -20
      && device.status == 5U && device.counter == 2U ? 0 : 1;
}
